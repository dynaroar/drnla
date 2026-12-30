#!/usr/bin/env python3
"""Reproduce the oopsla reach-ctx table (context vs no-context Ultimate reachability).

Python port of experiments/run_reach.sh + experiments/gen_noctx.py, pinned to the
single reproduction environment:
  - Inputs: pre-generated P_check programs  <DDRBASE>/<suite>/*_validate.c
            (built upstream by CIL `dyn_instr -val`; committed in the repo).
  - Checker: Ultimate Automizer reachability (no DIG involved).
  - For each validate.c: run WITH context, then generate a no-context variant
    (initializations -> __VERIFIER_nondet_int()) and run WITHOUT context.

Outputs a results table and (if a reference table is given) a regression diff:
result cells must match the reference; only the Time columns may differ.
"""
import argparse
import glob
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

# ---- no-context transform (ported verbatim from experiments/gen_noctx.py) ----
SKIP_PREFIXES = ("if_too_", "else_too_")


def make_noctx_text(lines):
    """Replace variable initializations in main's init section with nondet.

    Init section = between the 2nd '{' after 'int main(void)' and the first
    while/if line. Variables prefixed if_too_/else_too_ are preserved.
    """
    inner_brace = None
    init_end = None
    found_main = False
    brace_count = 0
    for i, line in enumerate(lines):
        s = line.strip()
        if "int main(void)" in s:
            found_main = True
        elif found_main and s == "{":
            brace_count += 1
            if brace_count == 2:
                inner_brace = i
        elif inner_brace is not None and init_end is None:
            if s.startswith("while") or s.startswith("if ") or s.startswith("if("):
                init_end = i
                break
    out = []
    for i, line in enumerate(lines):
        if inner_brace is not None and init_end is not None and inner_brace < i < init_end:
            m = re.match(r"^(\s+)(\w+)\s*=\s*(.+)\s*;", line)
            if m:
                indent, var, val = m.groups()
                if any(var.startswith(p) for p in SKIP_PREFIXES):
                    out.append(line)
                elif "__VERIFIER_nondet_int()" not in val:
                    out.append(f"{indent}{var} = __VERIFIER_nondet_int();\n")
                else:
                    out.append(line)
                continue
        out.append(line)
    return out


def gen_noctx(src_path, dst_path):
    with open(src_path) as f:
        lines = f.readlines()
    out = make_noctx_text(lines)
    with open(dst_path, "w") as f:
        f.writelines(out)
    # sanity: a no-context file must introduce at least one nondet in init,
    # otherwise the transform found no init section (treat as a warning).
    return any("__VERIFIER_nondet_int()" in l for l in out)


# ---- Ultimate reachability runner --------------------------------------------
def find_launcher(ultimate_home):
    jars = glob.glob(str(Path(ultimate_home) / "plugins" /
                         "org.eclipse.equinox.launcher_*.jar"))
    if not jars:
        sys.exit(f"ERROR: no equinox launcher jar under {ultimate_home}/plugins")
    return jars[0]


def classify(result_line):
    # Order matters: "incorrect" contains "correct".
    if result_line is None:
        return "unknown"
    rl = result_line.lower()
    if "incorrect" in rl:
        return "incorrect"
    if "correct" in rl:
        return "correct"
    return "unknown"


def run_ultimate(cfile, ultimate_home, launcher, toolchain, setting, timeout):
    data_dir = tempfile.mkdtemp(prefix="ult_data_")
    # osgi.configuration.area must be Ultimate's own config dir (holds config.ini
    # / bundle layout); only the -data workspace is a per-run temp. This matches
    # the invocation verified by hand (correct/incorrect) before writing this.
    cmd = [
        "java", f"-Dosgi.configuration.area={ultimate_home}/config",
        "-Xmx10G", "-Xss4m", "-jar", launcher, "-data", f"{data_dir}/data",
        "-tc", toolchain, "-s", setting, "-i", str(cfile),
        "--core.toolchain.timeout.in.seconds", str(timeout),
    ]
    start = time.time()
    try:
        # +30s wall grace over Ultimate's own timeout so we read its RESULT.
        proc = subprocess.run(cmd, cwd=ultimate_home, capture_output=True,
                              text=True, timeout=timeout + 30)
        out = proc.stdout + "\n" + proc.stderr
        result_lines = [l for l in out.splitlines() if "RESULT:" in l]
        result = classify(result_lines[-1] if result_lines else None)
        if result == "unknown" and "TIMEOUT" in out.upper():
            result = "TIMEOUT"
    except subprocess.TimeoutExpired:
        result = "TIMEOUT"
    finally:
        elapsed = time.time() - start
        shutil.rmtree(data_dir, ignore_errors=True)
    return result, round(elapsed, 1)


# ---- reference parsing + regression diff -------------------------------------
def parse_reference(path):
    """Parse reach-ctx-results-paper.md -> {benchmark: (ctx_result, noctx_result)}."""
    ref = {}
    if not path or not Path(path).exists():
        return ref
    for line in Path(path).read_text().splitlines():
        if not line.startswith("|"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 5 or cells[0] in ("Benchmark", "-----------"):
            continue
        if set(cells[0]) <= set("-: "):
            continue
        bench, ctx_r, _ctx_t, noctx_r, _noctx_t = cells[:5]
        ref[bench] = (ctx_r.lower(), noctx_r.lower())
    return ref


def main():
    ap = argparse.ArgumentParser()
    repro = Path(__file__).resolve().parents[1]   # reproduce/  (holds bundled reach-ctx-inputs/)
    art = Path(__file__).resolve().parents[1]      # DrNLA-reproduction/ (artifact root, holds deps/)
    # Same Ultimate as ddr validation (UAutomizer 0.2.2, launcher 1.5.800, Java 11);
    # run with Java 11 on PATH. (0.2.2 reproduces the reach-ctx result cells identically.)
    # Inputs (the P_check *_validate.c programs) and the paper reference table are
    # bundled under reproduce/reach-ctx-inputs/ so this runs from a clean unzip.
    ap.add_argument("--ultimate-home",
                    default=os.environ.get("ULTIMATE_HOME", str(art / "deps/UAutomizer-linux-0.2.2")))
    ap.add_argument("--ddrbase", default=str(repro / "reach-ctx-inputs"))
    ap.add_argument("--outdir", default=str(Path(__file__).resolve().parents[1] / "results"))
    ap.add_argument("--reference", default=str(repro / "reach-ctx-inputs/reach-ctx-results-paper.md"))
    ap.add_argument("--timeout", type=int, default=300)
    ap.add_argument("--limit", type=int, default=0, help="only first N validate files (0=all)")
    ap.add_argument("--reference-only", action="store_true",
                    help="run only the benchmarks present in the reference table")
    args = ap.parse_args()

    uh = Path(args.ultimate_home)
    launcher = find_launcher(uh)
    toolchain = str(uh / "config/AutomizerReach.xml")
    setting = str(uh / "config/svcomp-Reach-64bit-Automizer_Default.epf")
    for p in (toolchain, setting):
        if not Path(p).exists():
            sys.exit(f"ERROR: missing Ultimate config {p}")
    os.makedirs(args.outdir, exist_ok=True)

    ref = parse_reference(args.reference)
    validate_files = sorted(
        f for f in glob.glob(f"{args.ddrbase}/*/*_validate.c") if "_noctx" not in f
    )
    if args.reference_only:
        if not ref:
            sys.exit("ERROR: --reference-only given but no reference table parsed")
        before = len(validate_files)
        validate_files = [
            f for f in validate_files
            if f"{Path(f).parent.name}/{Path(f).stem}" in ref
        ]
        print(f"reference-only: {len(validate_files)}/{before} validate files "
              f"match the {len(ref)} reference rows")
    if args.limit:
        validate_files = validate_files[: args.limit]
    print(f"Ultimate: {uh.name} | launcher: {Path(launcher).name}")
    print(f"Running {len(validate_files)} validate files (ctx + noctx), timeout {args.timeout}s\n")

    rows = []  # (benchmark, ctx_result, ctx_time, noctx_result, noctx_time)
    noctx_dir = Path(args.outdir) / "noctx"
    noctx_dir.mkdir(exist_ok=True)
    for n, vf in enumerate(validate_files, 1):
        suite = Path(vf).parent.name
        bname = Path(vf).stem
        bench = f"{suite}/{bname}"
        print(f"[{n}/{len(validate_files)}] {bench}")
        ctx_r, ctx_t = run_ultimate(vf, str(uh), launcher, toolchain, setting, args.timeout)
        print(f"    ctx:   {ctx_r} ({ctx_t}s)")
        nf = noctx_dir / f"{suite}__{bname}_noctx.c"
        had_nondet = gen_noctx(vf, nf)
        if not had_nondet:
            print("    WARN: noctx transform added no nondet (no init section found?)")
        nc_r, nc_t = run_ultimate(str(nf), str(uh), launcher, toolchain, setting, args.timeout)
        print(f"    noctx: {nc_r} ({nc_t}s)")
        rows.append((bench, ctx_r, ctx_t, nc_r, nc_t))

    # write results markdown
    md = Path(args.outdir) / "reach-ctx-reproduced.md"
    with open(md, "w") as f:
        f.write("# Reproduced Ultimate Reachability: With Context vs No Context\n\n")
        f.write(f"Ultimate={uh.name} launcher={Path(launcher).name} timeout={args.timeout}s\n\n")
        f.write("| Benchmark | With Context Result | With Context Time (s) | "
                "No Context Result | No Context Time (s) |\n")
        f.write("|-----------|--------------------|-----------------------|"
                "-------------------|---------------------|\n")
        for bench, cr, ct, nr, nt in rows:
            f.write(f"| {bench} | {cr} | {ct} | {nr} | {nt} |\n")
    print(f"\nResults -> {md}")

    # regression diff vs reference (result cells only; times ignored)
    ref = parse_reference(args.reference)
    if ref:
        print(f"\n=== Regression diff vs {Path(args.reference).name} "
              f"({len(ref)} reference rows) ===")
        regressions, matched, missing = [], 0, 0
        for bench, cr, ct, nr, nt in rows:
            if bench not in ref:
                continue
            exp_ctx, exp_noctx = ref[bench]
            if cr == exp_ctx and nr == exp_noctx:
                matched += 1
            else:
                regressions.append((bench, (exp_ctx, exp_noctx), (cr, nr)))
        produced = {r[0] for r in rows}
        for bench in ref:
            if bench not in produced:
                missing += 1
        print(f"matched (result cells identical): {matched}")
        print(f"missing (in reference, not reproduced): {missing}")
        if regressions:
            print(f"REGRESSIONS: {len(regressions)}")
            for bench, exp, got in regressions:
                print(f"  {bench}: expected ctx/noctx={exp}, got={got}")
        else:
            print("REGRESSIONS: 0  (all reproduced result cells match the reference)")
    else:
        print("\n(no reference table found; skipping regression diff)")


if __name__ == "__main__":
    main()
