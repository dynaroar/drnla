#!/usr/bin/env python3
"""Run FuncTion on all ctl-diverse benchmarks (original and linearized): the
FuncTion columns of paper Table 5 (tab:t2fndiv).

Usage: run_function_diverse.py [timeout_seconds] [--limit N] [--jobs N]

Writes scripts/out/function_diverse_results.csv and prints a per-property summary.
Results: TRUE (property holds), UNKNOWN (inconclusive), TIMEOUT, or ERROR (FuncTion
stopped without an analysis result, for example on a parse error)."""
import argparse, csv, os, re, shlex, signal, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

REPO  = Path(os.environ.get("DRNLA_REPO", Path(__file__).resolve().parents[1]))
APRON = os.environ.get("APRON_LIB", str(Path.home()/".opam/4.07.0/share/apron/lib"))
FDIR  = REPO/"deps/function"
BENCH = REPO/"benchmarks/ctl-diverse"
OUT   = REPO/"scripts/out/function_diverse_results.csv"
NAME  = re.compile(r"(\w+)-nla-(.+)-(valid|invalid)(_lia)?_fn\.c$")
PROPS = ["afp", "agp", "egp", "afagp", "efegp", "agefp", "agafp", "afegp", "andefagp", "oragefp"]

def formula(prop):
    for line in (BENCH/"properties"/f"{prop}-nla.prop").read_text().splitlines():
        if line.startswith("function:"): return line.split(":", 1)[1].strip()
    sys.exit(f"no FuncTion formula for {prop}")

def analyze(path, timeout):
    prop, prog, version, lia = NAME.match(path.name).groups()
    ctl = formula(prop)
    m = re.search(r"// ARGS:\s*(.*)$", path.read_text(), re.M)
    env = dict(os.environ, LD_LIBRARY_PATH=APRON)
    t0 = time.time()
    p = subprocess.Popen(["./function", str(path), "-ctl", ctl] + shlex.split(m[1] if m else ""),
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                         errors="replace", env=env, cwd=FDIR, start_new_session=True)
    try:
        out, _ = p.communicate(timeout=timeout)
        r = re.search(r"Analysis Result: (TRUE|FALSE|UNKNOWN)", out)
        res = r[1] if r else "ERROR"
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL); p.communicate(); res = "TIMEOUT"
    return [prog, prop, version, "lia" if lia else "nla", ctl, res, round(time.time()-t0, 1)]

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("timeout", nargs="?", type=int, default=120)
    ap.add_argument("--limit", type=int, help="only run the first N files")
    ap.add_argument("--jobs", type=int, default=1, help="files to run at the same time")
    a = ap.parse_args()
    if not (FDIR/"function").exists(): sys.exit(f"FuncTion not found at {FDIR/'function'}")
    files = sorted(f for f in BENCH.glob("*_fn.c") if NAME.match(f.name))[:a.limit]
    OUT.parent.mkdir(parents=True, exist_ok=True)
    rows = []
    with open(OUT, "w", newline="") as fh, ThreadPoolExecutor(a.jobs) as pool:
        w = csv.writer(fh); w.writerow("program,property,version,variant,function_formula,result,time".split(","))
        for i, row in enumerate(pool.map(lambda f: analyze(f, a.timeout), files), 1):
            w.writerow(row); fh.flush(); rows.append(row)
            if i % 50 == 0: print(f"  [{i}/{len(files)}] ...", file=sys.stderr)
    print("\nFuncTion TRUE answers (V = valid, correct; I = invalid, unsound)")
    print(f"{'property':10} {'orig V':>7} {'orig I':>7} {'lia V':>7} {'lia I':>7}")
    tot = [0]*4
    for prop in PROPS:
        c = [sum(r[1] == prop and r[3] == v and r[2] == k and r[5] == "TRUE" for r in rows)
             for v in ("nla", "lia") for k in ("valid", "invalid")]
        tot = [x+y for x, y in zip(tot, c)]; print(f"{prop:10} " + " ".join(f"{x:7}" for x in c))
    print(f"{'total':10} " + " ".join(f"{x:7}" for x in tot))
    for k in ("TIMEOUT", "ERROR", "FALSE"): print(f"{k}: {sum(r[5] == k for r in rows)}")
    print(f"Results written to {OUT}")

if __name__ == "__main__": main()
