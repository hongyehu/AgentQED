#!/usr/bin/env bash
set -euo pipefail
if [ "$#" -ne 3 ]; then
    echo 'Usage: bash certify.sh CODE.json X|Z CUTOFF' >&2
    exit 2
fi
dir=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export OMP_NUM_THREADS=${QD_THREADS:-1}
python3 "$dir/prep_cert.py" "$1" "$2" "$tmp/input"
# On expensive cutoffs, a verified upper witness can settle the decision immediately.
if (( $3 >= 38 )); then
    if python3 "$dir/quick_witness.py" "$1" "$2" "$3" "$tmp"; then
        if test -s "$tmp/hit.json"; then
            cat "$tmp/hit.json"
            exit 0
        fi
    else
        echo 'Optional sampling stopped. Continuing with exhaustive polygon search.' >&2
    fi
fi
g++ -std=c++17 -O3 -march=native -fopenmp "$dir/cycles.cpp" -o "$tmp/cycles"
"$tmp/cycles" "$3" <"$tmp/input"
