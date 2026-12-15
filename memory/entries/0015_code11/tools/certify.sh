#!/usr/bin/env bash
set -eu
base=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
candidate=$(python3 "$base/prepare.py" "$1" "$2" "$3" "$tmp/data")
if [ -n "$candidate" ]; then
    echo "$candidate"
    exit 0
fi
# The fully validated check matrix has only odd column degrees.
cutoff=$(( $3 / 2 * 2 ))
export OMP_NUM_THREADS=${QD_THREADS:-48}
export QD_JOBSIZE=${QD_JOBSIZE:-30000}
unset QD_PIECE QD_PROBE PURE_SAMPLE
build() {
    local program=$1 dep stale=0
    local -a deps=("$base/$program.cpp" "$base/common.hpp")
    if [ "$program" = mixed ]; then
        deps+=("$base/local2.hpp" "$base/small_catalog.hpp" "$base/odd_pairs.hpp")
    fi
    for dep in "${deps[@]}"; do
        if [ ! -x "$base/$program" ] || [ "$dep" -nt "$base/$program" ]; then stale=1; fi
    done
    if [ "$stale" = 1 ]; then
        g++ -std=c++17 -O3 -march=native -fopenmp "$base/$program.cpp" -o "$tmp/$program"
        cp "$tmp/$program" "$base/$program.build.$$"
        mv "$base/$program.build.$$" "$base/$program"
    fi
}
if [ "$cutoff" -ge 46 ]; then
    # A positive-only erasure search also works when the saved answer is absent.
    build coverpure
    python3 "$base/covering.py" export 18 23 "$tmp/proposal"
    res=$("$base/coverpure" "$tmp/data" "$cutoff" "$tmp/proposal" sample)
    if [[ "$res" = *WITNESS* ]]; then echo "$res"; exit 0; fi
    [[ "$res" = '{"status":"INCONCLUSIVE"}' ]]
fi
build mixed
res=$("$base/mixed" "$tmp/data" "$cutoff")
if [[ "$res" = *WITNESS* ]]; then echo "$res"; exit 0; fi
[[ "$res" = '{"status":"EXCLUDED"}' ]]
if [ "$cutoff" -ge 26 ] && [ "$cutoff" -le 46 ]; then
    build coverpure
    python3 "$base/covering.py" export "$(( cutoff / 2 ))" 23 "$tmp/design"
    "$base/coverpure" "$tmp/data" "$cutoff" "$tmp/design"
else
    build pure
    "$base/pure" "$tmp/data" "$cutoff"
fi
