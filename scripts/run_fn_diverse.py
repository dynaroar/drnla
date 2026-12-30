#!/usr/bin/env python3
"""Run FuncTion on every ctl-diverse benchmark, original (_fn.c) and linearized (_lia_fn.c).

Writes results/fn_diverse_results.csv and prints, per variant, the number of correct,
unsound (an invalid property reported TRUE) and unknown results.
Usage: run_fn_diverse.py [--timeout SECONDS] [--limit N] [--jobs N]
"""
import argparse, collections, csv, os, re, shlex, signal, subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT  = Path(__file__).resolve().parents[1]
BENCH = ROOT/"benchmarks/ctl-diverse"
FUNC  = ROOT/"deps/function/function"
APRON = os.environ.get("APRON_LIB", str(Path.home()/".opam/4.07.0/share/apron/lib"))
NAME  = re.compile(r"(\w+)-nla-(.+)-(valid|invalid)(_lia)?_fn\.c$")

def ctl_prop(prop):
    for line in (BENCH/f"properties/{prop}-nla.prop").read_text().splitlines():
        if line.startswith("function:"): return line.split(":", 1)[1].strip()

def run_one(path, timeout):
    prop, prog, version, lia = NAME.match(path.name).groups()
    m = re.search(r"// ARGS:\s*(.*)$", path.read_text(), re.M)
    cmd = [str(FUNC), str(path), "-ctl", ctl_prop(prop)] + (shlex.split(m.group(1)) if m else [])
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                         env=dict(os.environ, LD_LIBRARY_PATH=APRON), cwd=FUNC.parent,
                         start_new_session=True)
    try:
        out, _ = p.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL); p.communicate(); out = ""
    r = re.search(r"Analysis Result: (TRUE|FALSE)", out)
    return [prog, prop, version, "lia" if lia else "nla", r.group(1) if r else "UNK"]

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--timeout", type=int, default=30)
    ap.add_argument("--limit", type=int, default=0, help="only the first N files (0 = all)")
    ap.add_argument("--jobs", type=int, default=4)
    a = ap.parse_args()
    files = sorted(BENCH.glob("*_fn.c"))
    if a.limit: files = files[:a.limit]
    with ThreadPoolExecutor(a.jobs) as ex:
        rows = list(ex.map(lambda f: run_one(f, a.timeout), files))
    out = ROOT/"results/fn_diverse_results.csv"
    out.parent.mkdir(exist_ok=True)
    with open(out, "w", newline="") as f:
        w = csv.writer(f); w.writerow(["program", "property", "version", "variant", "result"]); w.writerows(rows)
    for variant in ("nla", "lia"):
        c = collections.Counter()
        for _, _, version, v, res in rows:
            if v != variant: continue
            want = "TRUE" if version == "valid" else "FALSE"
            c["correct" if res == want else "unsound" if res == "TRUE" else "unknown"] += 1
        print(f"FuncTion {variant}: correct={c['correct']} unsound={c['unsound']} unknown={c['unknown']}")
    print(f"-> {out}")

if __name__ == "__main__":
    main()
