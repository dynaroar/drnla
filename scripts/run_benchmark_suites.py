#!/usr/bin/env python3
"""Reproduce the paper's benchmark-suite tables: DrNLA ddr rewrite + T2/FuncTion enabling.

Python port of benchmarks/run + Parsers.pm (ddr/t2/function) for the classic
suites. Pinned environment (see MANIFEST.md):
  - ddr:   drnla.py with DIG a6a4d04, Ultimate 0.2.2 under Java 11,
           the Python 3.12 venv as CONDA_HOME; --prop termination, --refine 8 (16 for
           ctl-multi), --lbnd 600 for pldi13small suites.
  - T2:    mono deps/T2/src/bin/Debug/T2.exe -input_t2 <f.t2> -CTL "<prop>"
  - FuncTion: deps/function/function <f_fn.c> -ctl "<prop>" <ARGS>  (Apron 4.07.0)
Runs each verifier on the ORIGINAL and the DrNLA-LINEARIZED (_lia) encodings.
Results are written incrementally to results/benchmark-results.csv (resumable),
then per-suite tables + a regression diff vs the committed ddr-*.tex.
"""
import argparse, glob, os, re, shlex, subprocess, sys, time, tempfile, shutil, csv, signal
from pathlib import Path

# Paths default to THIS repository root, so the bundled
# src/, benchmarks/ and the wired deps/ are used out of the box. Only DIG and the
# Python venv must point at your own built checkouts (they cannot be bundled).
# Override any path with the env var shown if your layout differs.
ART  = Path(__file__).resolve().parents[1]                 # repository root
REPO = Path(os.environ.get("DRNLA_REPO", ART))             # holds benchmarks/ and deps/{T2,function}
WT   = Path(os.environ.get("DRNLA_WT",   ART))             # holds src/ and deps/{dig,dyn_instr,UAutomizer-linux-0.2.2}
DIG  = Path(os.environ.get("DIG_ROOT",   ART/"deps/dig"))  # DIG a6a4d04 checkout (wire deps/dig -> it)
VENV = Path(os.environ.get("DRNLA_VENV", ART/".venv-dig/bin/python"))  # Python 3.12 DIG venv
J11  = os.environ.get("JAVA11_BIN", "/usr/lib/jvm/java-11-openjdk-amd64/bin")
ULT_DDR = WT/"deps/UAutomizer-linux-0.2.2"          # Ultimate 0.2.2 (launcher 1.5.800): ddr + reach-ctx
APRON = Path(os.environ.get("APRON_LIB", str(Path.home()/".opam/4.07.0/share/apron/lib")))
T2EXE = "src/bin/Debug/T2.exe"
FUNC  = REPO/"deps/function/function"

SUITES = {   # dir -> (refine, lbnd)
    "ctl-svcomp":              (8,  None),
    "ctl-multi":               (16, None),
    "ctl-pldi13small-nla":     (8,  600),
    "ctl-pldi13small-nla-rest":(8,  600),
    "ctl-pldi13small-nlas":    (8,  600),
    "real-world":              (16, None),   # appendix Real-World table (10 curated programs)
}

# The real-world dir holds exploratory extras; the paper curates these 10 (appendix table).
REALWORLD = ["projectile-valid", "compound-interest-valid", "population-valid",
             "volume-threshold-valid", "squared-error-valid", "distance-valid",
             "collision-detect-valid", "adc-calibration-valid", "motor-torque-valid",
             "polynomial-check-valid"]

def ddr_env():
    e = dict(os.environ)
    e["PATH"] = J11 + ":" + e.get("PATH", "")
    e["CONDA_HOME"] = str(VENV)
    e["DIG_HOME"] = str(DIG/"src/dig.py")
    e["ULTIMATE_HOME"] = str(ULT_DDR)
    return e

def run(cmd, timeout, env=None, cwd=None):
    # Start in a new process group so a timeout kills the whole tree
    # (drnla + its Ultimate/DIG children), preventing memory accumulation.
    try:
        p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             text=True, env=env, cwd=cwd, start_new_session=True)
    except Exception as e:
        return f"RUNERR: {e}", False
    try:
        out, _ = p.communicate(timeout=timeout)
        return out, False
    except subprocess.TimeoutExpired:
        try:
            os.killpg(os.getpgid(p.pid), signal.SIGKILL)
        except Exception:
            pass
        try:
            out, _ = p.communicate(timeout=15)
        except Exception:
            out = ""
        return (out or ""), True

# ---- parsers (ported from Parsers.pm) ----
def parse_ddr(out, timed_out):
    result, t, iters = "UNK", -1.0, 0
    for line in out.splitlines():
        if re.search(r"FINAL-OU:MAP:.*exact", line) or re.search(r"\bMAP:.*exact", line):
            result = "Exact"
        if re.search(r"\bMAP:.*approx", line):
            result = "Appx"
        if "RESULT:unknown" in line:
            result = "UNK"
        m = re.search(r"TIME-TOTAL:(\d+\.\d+)s", line)
        if m: t = float(m.group(1))
        if "th refinement result" in line:
            iters += 1
    if timed_out or (t >= 900):
        result = "Appx";
        if t < 0: t = 900.0
    return result, (round(t, 1) if t >= 0 else None), iters

def parse_t2(out):
    if "Temporal proof succeeded" in out: return "TRUE"
    if "Temporal proof failed" in out: return "FALSE"
    if "Native Crash Reporting" in out: return "CRASH"
    if "Parse error" in out: return "PARSE"
    return "UNK"

def parse_function(out):
    if "Analysis Result: TRUE" in out: return "TRUE"
    if "Analysis Result: FALSE" in out: return "FALSE"
    if "Analysis Result: UNKNOWN" in out: return "UNK"
    return "UNK"

# ---- CTL property + FuncTion args (ported from run getCTLprop/getFuncTionArgs) ----
def prop_file(c, suite):
    p = Path(c)
    if suite.startswith("ctl-pldi13"):
        name = re.sub(r"-(in)?valid(_.*)?\.c$", ".prop", p.name)
        return p.parent/name
    if suite == "real-world" and "//CTL [AF](p>0)" in p.read_text():   # loop-guard programs
        return p.parent/"properties"/"afp-nla.prop"
    return p.parent/"properties"/"efandefp-nla.prop"

def ctl_prop(c, suite, tool):
    pf = prop_file(c, suite)
    if not pf.exists(): return None
    for line in pf.read_text().splitlines():
        if line.startswith(f"{tool}:"):
            return line.split(":", 1)[1].strip()
    return None

def fn_args(fn_c):
    try:
        for line in Path(fn_c).read_text().splitlines():
            m = re.search(r"// ARGS:\s*(.*)$", line)
            if m: return m.group(1).strip()
    except IOError:
        pass
    return ""

def lia_file(c, suffix):
    """Linearized input for c: _lia (validated by Ultimate) or _manlia (validated by hand)."""
    f = c[:-2]+"_lia"+suffix
    return f if Path(f).exists() else c[:-2]+"_manlia"+suffix

def core_benchmarks(suite):
    d = REPO/"benchmarks"/suite
    if suite == "real-world":                      # curated list, not glob-all
        return [str(d/f"{s}.c") for s in REALWORLD if (d/f"{s}.c").exists()]
    files = glob.glob(str(d/"*.c"))
    return sorted(f for f in files
                  if not re.search(r"_(lia|fn|coar|manlia|instr)", Path(f).name))

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--timeout", type=int, default=900)
    ap.add_argument("--t2-timeout", type=int, default=120)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--suites", default=",".join(SUITES))
    ap.add_argument("--outdir", default=str(Path(__file__).resolve().parents[1]/"results"))
    args = ap.parse_args()
    os.makedirs(args.outdir, exist_ok=True)
    csvf = Path(args.outdir)/"benchmark-results.csv"
    done = set()
    if csvf.exists():
        with open(csvf) as f:
            for row in csv.DictReader(f):
                done.add((row["suite"], row["benchmark"]))
    fcsv = open(csvf, "a", newline="")
    w = csv.writer(fcsv)
    if csvf.stat().st_size == 0:
        w.writerow(["suite","benchmark","ddr_result","ddr_time","ddr_iters",
                    "t2_orig","t2_lia","fn_orig","fn_lia"]); fcsv.flush()

    for suite in args.suites.split(","):
        refine, lbnd = SUITES[suite]
        bms = core_benchmarks(suite)
        if args.limit: bms = bms[:args.limit]
        for c in bms:
            stem = Path(c).stem
            if (suite, stem) in done:
                print(f"[skip] {suite}/{stem}"); continue
            print(f"[{suite}/{stem}] ddr(refine={refine},lbnd={lbnd}) ...", flush=True)
            # --- ddr ---
            cmd = [str(VENV), "drnla.py", "-i", c, "-timeout", str(args.timeout),
                   "--prop", "termination", "--refine", str(refine)]
            if lbnd: cmd += ["--lbnd", str(lbnd)]
            out, to = run(cmd, args.timeout+60, env=ddr_env(), cwd=str(WT/"src"))
            dres, dtime, diters = parse_ddr(out, to)
            # save the ddr log per benchmark for later crash diagnosis / one-by-one review
            logdir = Path(args.outdir)/"logs"/suite; logdir.mkdir(parents=True, exist_ok=True)
            (logdir/f"{stem}.ddr.log").write_text(out)
            # flag crash-signature (traceback) vs legitimate no-invariants/timeout
            crash = ("Traceback (most recent call last)" in out)
            tag = " [CRASH]" if crash else ""
            print(f"    ddr: {dres} time={dtime} iters={diters}{tag}", flush=True)
            # --- T2 (orig + lia) ---
            t2p = ctl_prop(c, suite, "t2")
            def t2run(t2file):
                if not t2p or not Path(t2file).exists(): return "NA"
                o,_ = run(["mono", T2EXE, "-input_t2", t2file, "-CTL", t2p],
                          args.t2_timeout, cwd=str(REPO/"deps/T2"))
                return parse_t2(o)
            t2o = t2run(c[:-2]+".t2"); t2l = t2run(lia_file(c, ".t2"))
            # --- FuncTion (orig + lia) ---
            fp = ctl_prop(c, suite, "function")
            def fnrun(fnfile):
                if not fp or not Path(fnfile).exists(): return "NA"
                e = dict(os.environ); e["LD_LIBRARY_PATH"] = str(APRON)
                argline = fn_args(fnfile)
                o,_ = run([str(FUNC), fnfile, "-ctl", fp] + shlex.split(argline),
                          args.t2_timeout, env=e, cwd=str(REPO/"deps/function"))
                return parse_function(o)
            fno = fnrun(c[:-2]+"_fn.c"); fnl = fnrun(lia_file(c, "_fn.c"))
            print(f"    t2: orig={t2o} lia={t2l} | fn: orig={fno} lia={fnl}", flush=True)
            w.writerow([suite, stem, dres, dtime, diters, t2o, t2l, fno, fnl]); fcsv.flush()
    fcsv.close()
    print(f"\nDONE. Results CSV: {csvf}")

if __name__ == "__main__":
    main()
