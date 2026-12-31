#!/usr/bin/env python3
"""Re-run ONLY T2 + FuncTion over the classic suites to capture per-call wall
times (the original ddr run recorded verdicts but not T2/FuncTion times).
Writes results/t2fn-times.csv consumed by gen_tex.py for the improvements tables.
Verdicts are also recorded for a consistency cross-check vs benchmark-results.csv.
No ddr / DIG / Ultimate involved -> fast."""
import csv, glob, os, re, shlex, subprocess, signal, time
from pathlib import Path

# Defaults to this artifact root (bundled benchmarks/ + wired deps/); override with env.
REPO  = Path(os.environ.get("DRNLA_REPO", Path(__file__).resolve().parents[1]))
APRON = Path(os.environ.get("APRON_LIB", str(Path.home()/".opam/4.07.0/share/apron/lib")))
T2EXE = "src/bin/Debug/T2.exe"
FUNC  = REPO/"deps/function/function"
HERE  = Path(__file__).resolve().parent
OUT   = HERE.parent/"results/t2fn-times.csv"
SUITES= ["ctl-svcomp","ctl-multi","ctl-pldi13small-nla",
         "ctl-pldi13small-nla-rest","ctl-pldi13small-nlas"]
TIMEOUT=120

def run(cmd, timeout, env=None, cwd=None):
    t0=time.time()
    try:
        p=subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           text=True, env=env, cwd=cwd, start_new_session=True)
    except Exception as e:
        return f"RUNERR:{e}", time.time()-t0
    try:
        out,_=p.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        try: os.killpg(os.getpgid(p.pid), signal.SIGKILL)
        except Exception: pass
        try: out,_=p.communicate(timeout=15)
        except Exception: out=""
    return out or "", time.time()-t0

def parse_t2(o):
    if "Temporal proof succeeded" in o: return "TRUE"
    if "Temporal proof failed" in o: return "FALSE"
    if "Native Crash Reporting" in o: return "CRASH"
    if "Parse error" in o: return "PARSE"
    return "UNK"
def parse_fn(o):
    if "Analysis Result: TRUE" in o: return "TRUE"
    if "Analysis Result: FALSE" in o: return "FALSE"
    if "Analysis Result: UNKNOWN" in o: return "UNK"
    return "UNK"

def prop_file(c, suite):
    p=Path(c)
    if suite.startswith("ctl-pldi13"):
        return p.parent/re.sub(r"-(in)?valid(_.*)?\.c$", ".prop", p.name)
    return p.parent/"properties"/"efandefp-nla.prop"
def ctl_prop(c, suite, tool):
    pf=prop_file(c,suite)
    if not pf.exists(): return None
    for line in pf.read_text().splitlines():
        if line.startswith(f"{tool}:"): return line.split(":",1)[1].strip()
    return None
def fn_args(fn_c):
    try:
        for line in Path(fn_c).read_text().splitlines():
            m=re.search(r"// ARGS:\s*(.*)$", line)
            if m: return m.group(1).strip()
    except IOError: pass
    return ""
def lia_file(base, ext):
    """Linearized input: _lia (validated by Ultimate), else _manlia (validated by hand)."""
    man = Path(f"{base}_manlia{ext}")
    lia = Path(f"{base}_lia{ext}")
    return str(man if man.exists() and not lia.exists() else lia)

def core(suite):
    return sorted(f for f in glob.glob(str(REPO/"benchmarks"/suite/"*.c"))
                  if not re.search(r"_(lia|fn|coar|manlia|instr)", Path(f).name))

def main():
    done=set()
    if OUT.exists():
        done={r["benchmark"] for r in csv.DictReader(open(OUT))}
    f=open(OUT,"a",newline=""); w=csv.writer(f)
    if OUT.stat().st_size==0:
        w.writerow(["suite","benchmark","t2_orig","t2_orig_t","t2_lia","t2_lia_t",
                    "function_orig","function_orig_t","function_lia","function_lia_t"]); f.flush()
    for suite in SUITES:
        t2p=None
        for c in core(suite):
            stem=Path(c).stem
            if stem in done: print(f"[skip] {stem}"); continue
            t2p=ctl_prop(c,suite,"t2"); fp=ctl_prop(c,suite,"function")
            def t2run(tf):
                if not t2p or not Path(tf).exists(): return "NA",None
                o,t=run(["mono",T2EXE,"-input_t2",tf,"-CTL",t2p],TIMEOUT,cwd=str(REPO/"deps/T2"))
                return parse_t2(o),round(t,1)
            def fnrun(ff):
                if not fp or not Path(ff).exists(): return "NA",None
                e=dict(os.environ); e["LD_LIBRARY_PATH"]=str(APRON)
                a=fn_args(ff)
                o,t=run([str(FUNC),ff,"-ctl",fp]+shlex.split(a),TIMEOUT,
                        env=e,cwd=str(REPO/"deps/function"))
                return parse_fn(o),round(t,1)
            t2o,t2ot=t2run(c[:-2]+".t2"); t2l,t2lt=t2run(lia_file(c[:-2],".t2"))
            fno,fnot=fnrun(c[:-2]+"_fn.c"); fnl,fnlt=fnrun(lia_file(c[:-2],"_fn.c"))
            w.writerow([suite,stem,t2o,t2ot,t2l,t2lt,fno,fnot,fnl,fnlt]); f.flush()
            print(f"[{suite}/{stem}] t2 {t2o}/{t2ot} {t2l}/{t2lt} | fn {fno}/{fnot} {fnl}/{fnlt}", flush=True)
    f.close(); print(f"\nDONE -> {OUT}")

if __name__=="__main__": main()
