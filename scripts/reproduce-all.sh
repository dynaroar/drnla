#!/usr/bin/env bash
# Reproduction driver, runs INSIDE the Docker image. One table, or all of them.
#
#   all   (default) : reproduce every result table (many hours; see README for estimate)
#   rewrite         : paper Table 3 (tab:res1)    DrNLA NLA->LIA rewrite results (+ appendix ddr-*.tex)
#   verifiers       : paper Table 4 (tab:res4)    T2 & FuncTion, original vs linearized (+ improvements-*.tex)
#   diverse         : paper Table 5 (tab:t2fndiv) T2 & FuncTion over the 320 ctl-diverse
#   context         : paper Table 6 (tab:ctx)     reachability with vs without context
#   smoke           : a ~few-minute sanity pass over all tables
# (paper Tables 1 and 2 are descriptive: refinement cases and suites overview. They are not reproduced.)
#
# Scope override for a quick check: set SMOKE=1 (used by the `smoke` target).
set -uo pipefail

TARGET="${1:-all}"
DRNLA=/opt/drnla
OUT=/work/out
mkdir -p "$OUT"

export APRON_LIB="$DRNLA/deps/function/aprondeps"
# Ultimate's bundled z3/cvc4 MUST be on PATH: its .epf invokes the external solver by bare
# name (`z3 ...`, `cvc4 ...`); without them Ultimate silently falls back to its Java solver
# (SMTInterpol, no nonlinear) and returns "unknown" on the nonlinear P_check, turning every
# Exact result into approximate. This is the key reproduction requirement.
export PATH="$DRNLA/deps/UAutomizer-linux-0.2.2:/usr/lib/jvm/java-11-openjdk-amd64/bin:$PATH"
mkdir -p "$HOME/tmp"                       # DrNLA per-run scratch (settings.tmpdir)

# persist results on the host: point $DRNLA/results at the mounted volume
# (the drivers default their output to <root>/results)
ln -sfn "$OUT" "$DRNLA/results"
cd "$DRNLA/scripts"

# ---- scope: full by default; SMOKE=1 scopes every table to a quick subset ----
if [ "$TARGET" = smoke ]; then SMOKE=1; TARGET=all; fi
if [ "${SMOKE:-0}" = 1 ]; then
  MASTER_ARGS="--suites ctl-pldi13small-nlas --limit 1 --timeout 300 --t2-timeout 60"
  REACH_ARGS="--reference-only --limit 2 --timeout 180"
  DIVERSE_N=3 ; DO_CLEAN=0 ; DO_T2FN=0
else
  # full run; each can be overridden via -e (e.g. -e MASTER_ARGS="--suites ctl-multi --timeout 900")
  MASTER_ARGS="${MASTER_ARGS:---timeout 900}"
  REACH_ARGS="${REACH_ARGS:---reference-only}"
  DIVERSE_N="${DIVERSE_N:-}" ; DO_CLEAN="${DO_CLEAN:-1}" ; DO_T2FN="${DO_T2FN:-1}"
fi

banner(){ echo; echo "========== $* =========="; }
run_suites(){ python3 run_benchmark_suites.py $MASTER_ARGS; }   # ddr + T2/FuncTion; resumable (shared by rewrite/verifiers)

rewrite(){  # paper Table 3 (tab:res1) (+ Apx. per-benchmark ddr-*.tex)
  banner "rewrite  DrNLA NLA->LIA results (paper Table 3 (tab:res1) + appendix)"
  run_suites
  [ "$DO_CLEAN" = 1 ] && python3 clean_validated_logged.py || echo "(skip clean_validated_logged in smoke)"
  python3 gen_tex.py
  echo "-> results/tex/ddr-*.tex , results/benchmark-results.csv , results/clean-validated-logged/"
}
context(){  # paper Table 6 (tab:ctx) (reach-ctx, appendix)
  banner "context  reachability with vs without context (paper Table 6 (tab:ctx))"
  python3 run_reach_ctx.py $REACH_ARGS
  echo "-> results/reach-ctx-reproduced.md"
}
verifiers(){  # paper Table 4 (tab:res4) (T2 & FuncTion on classic suites)
  banner "verifiers  T2 & FuncTion, original vs linearized (paper Table 4 (tab:res4))"
  run_suites
  [ "$DO_T2FN" = 1 ] && python3 rerun_t2fn.py || echo "(skip rerun_t2fn times in smoke)"
  python3 gen_tex.py
  echo "-> results/tex/improvements-*-t2-function.tex , results/t2fn-times.csv"
}
diverse(){  # paper Table 5 (tab:t2fndiv) (T2 & FuncTion over 320 ctl-diverse)
  banner "diverse  T2 & FuncTion over the 320 ctl-diverse instances (paper Table 5 (tab:t2fndiv))"
  if [ -n "$DIVERSE_N" ]; then
    # line-limited copy placed NEXT TO the original so its $0-relative BASE resolves correctly
    tmp="$DRNLA/scripts/.run_t2_diverse_smoke.sh"
    sed "s|for t2file in \"\$BENCH\"/\*.t2; do|__k=0; for t2file in \"\$BENCH\"/*.t2; do __k=\$((__k+1)); [ \$__k -gt $DIVERSE_N ] \&\& break;|" \
        "$DRNLA/scripts/run_t2_diverse.sh" > "$tmp"
    ( cd "$DRNLA" && bash scripts/.run_t2_diverse_smoke.sh 60 ) ; rm -f "$tmp"
    python3 "$DRNLA/scripts/run_function_diverse.py" 60 --limit "$DIVERSE_N"
    echo "(smoke: first $DIVERSE_N diverse files per tool)"
  else
    ( cd "$DRNLA" && bash scripts/run_t2_diverse.sh )
    python3 "$DRNLA/scripts/run_function_diverse.py"
  fi
  cp -f "$DRNLA/scripts/out/t2_diverse_results.csv" "$DRNLA/scripts/out/function_diverse_results.csv" "$OUT/" 2>/dev/null || true
  echo "-> results/t2_diverse_results.csv , results/function_diverse_results.csv"
}

echo "== DrNLA reproduction: target=$TARGET  smoke=${SMOKE:-0} =="
echo "   DIG=$(cd $DRNLA/deps/dig && git rev-parse --short HEAD 2>/dev/null)  Ultimate=$(ls -d $DRNLA/deps/UAutomizer-linux-* | xargs -n1 basename)  mono=$(mono --version 2>&1 | head -1 | awk '{print $NF}')"

case "$TARGET" in
  rewrite)   rewrite ;;
  context)   context ;;
  verifiers) verifiers ;;
  diverse)   diverse ;;
  all)  rewrite; context; verifiers; diverse; banner "regression vs paper (appendix tables)"; python3 regression_diff.py || true ;;
  *) echo "unknown target: $TARGET (use rewrite|context|verifiers|diverse|all|smoke)"; exit 2 ;;
esac

# hand results back to the host user (the container runs as root)
if [ -n "${HOST_UID:-}" ]; then chown -R "${HOST_UID}:${HOST_GID:-$HOST_UID}" "$OUT" 2>/dev/null || true; fi
echo; echo "== done ($TARGET). tables + results are in ./results on the host =="
