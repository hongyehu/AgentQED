#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 3 ]]; then
    echo 'Usage: bash certify.sh CODE.json X|Z CUTOFF' >&2
    exit 2
fi
dir=$(cd "$(dirname "$0")" && pwd)
# Try a mixed-block strip witness before the full polygon search.
hit=$(python3 "$dir/strip_upper.py" "$1" "$2" "$3")
if [[ -n $hit ]]; then
    echo "$hit"
    exit 0
fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export OMP_NUM_THREADS=${QD_THREADS:-1}
python3 "$dir/prep_cert.py" "$1" "$2" "$tmp/input"
g++ -std=c++17 -O3 -march=native -fopenmp "$dir/cycles.cpp" -o "$tmp/cycles"
"$tmp/cycles" "$3" < "$tmp/input"
