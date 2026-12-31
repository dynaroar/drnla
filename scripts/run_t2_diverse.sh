#!/bin/bash
# Run T2 on all ctl-diverse benchmarks (both NLA and LIA) and collect results.
# Usage: ./run_t2_diverse.sh [timeout_seconds]

TIMEOUT=${1:-30}
BASE="$(cd "$(dirname "$0")/.." && pwd)"
T2="$BASE/deps/T2"
BENCH="$BASE/benchmarks/ctl-diverse"
PROPDIR="$BENCH/properties"
OUTFILE="$BASE/scripts/out/t2_diverse_results.csv"

mkdir -p "$(dirname "$OUTFILE")"
echo "program,property,version,variant,t2_formula,result" > "$OUTFILE"

count=0
total=$(ls "$BENCH"/*.t2 2>/dev/null | wc -l)

for t2file in "$BENCH"/*.t2; do
    fname=$(basename "$t2file" .t2)
    count=$((count + 1))

    # Parse filename: {prop}-nla-{program}-{valid|invalid}[_lia]
    # Determine if LIA
    if [[ "$fname" == *_lia ]]; then
        variant="lia"
        base="${fname%_lia}"
    else
        variant="nla"
        base="$fname"
    fi

    # Extract property id from filename
    # e.g. afagp-nla-cohencu5-valid -> prop=afagp
    prop_id=$(echo "$base" | sed 's/-nla-.*//')

    # Extract version (valid/invalid)
    if [[ "$base" == *-valid ]]; then
        version="valid"
    else
        version="invalid"
    fi

    # Extract program name
    prog=$(echo "$base" | sed "s/^${prop_id}-nla-//" | sed 's/-\(valid\|invalid\)$//')

    # Get T2 formula from prop file
    propfile="$PROPDIR/${prop_id}-nla.prop"
    if [ ! -f "$propfile" ]; then
        echo "WARN: prop file not found: $propfile" >&2
        continue
    fi
    t2_formula=$(grep '^t2:' "$propfile" | sed 's/^t2: *//')

    # Run T2
    result=$(cd "$T2" && timeout "${TIMEOUT}s" mono src/bin/Debug/T2.exe -input_t2 "$t2file" -CTL "$t2_formula" 2>&1 | tail -1)

    if echo "$result" | grep -q "succeeded"; then
        res="proved"
    elif echo "$result" | grep -q "failed"; then
        res="failed"
    else
        res="timeout"
    fi

    echo "$prog,$prop_id,$version,$variant,$t2_formula,$res" >> "$OUTFILE"

    # Progress
    if [ $((count % 50)) -eq 0 ]; then
        echo "  [$count/$total] ..." >&2
    fi
done

echo "Results written to $OUTFILE" >&2
echo "" >&2

# Print summary
echo "=== T2 Results Summary ===" >&2
echo "" >&2
echo "LIA valid:" >&2
grep ",lia," "$OUTFILE" | grep ",valid," | cut -d, -f6 | sort | uniq -c | sort -rn >&2
echo "" >&2
echo "LIA invalid:" >&2
grep ",lia," "$OUTFILE" | grep ",invalid," | cut -d, -f6 | sort | uniq -c | sort -rn >&2
echo "" >&2
echo "NLA valid:" >&2
grep ",nla," "$OUTFILE" | grep ",valid," | cut -d, -f6 | sort | uniq -c | sort -rn >&2
echo "" >&2
echo "NLA invalid:" >&2
grep ",nla," "$OUTFILE" | grep ",invalid," | cut -d, -f6 | sort | uniq -c | sort -rn >&2
