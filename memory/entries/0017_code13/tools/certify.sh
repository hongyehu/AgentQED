#!/usr/bin/env bash
set -euo pipefail
base=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
input=$1
sector=$2
cutoff=$3
export OMP_NUM_THREADS=${QD_THREADS:-48}
unset ONLYSIDE ONLYMASK PROFILE VBIAS KB
proposal=$(python3 "$base/prep.py" "$input" "$sector" "$cutoff" "$work/data")
if [[ -n "$proposal" ]]; then echo "$proposal"; exit 0; fi
build() {
    local name=$1
    if [[ ! -x "$base/$name" || "$base/$name.cpp" -nt "$base/$name" || "$base/common.hpp" -nt "$base/$name" || "$base/homogeneous.hpp" -nt "$base/$name" || "$base/blockinfo.hpp" -nt "$base/$name" || "$base/adaptive.hpp" -nt "$base/$name" || "$base/selector.hpp" -nt "$base/$name" ]]; then
        g++ -O3 -march=native -std=c++17 -fopenmp "$base/$name.cpp" -o "$work/$name"
        cp "$work/$name" "$base/$name.build.$$"
        mv "$base/$name.build.$$" "$base/$name"
    fi
}
build mixed
out=$("$base/mixed" "$work/data" "$cutoff")
if [[ "$out" == *WITNESS* ]]; then echo "$out"; exit 0; fi
[[ "$out" == '{"status":"EXCLUDED"}' ]]
build factor
"$base/factor" "$work/data" "$cutoff"
