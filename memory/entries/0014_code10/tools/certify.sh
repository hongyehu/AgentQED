#!/usr/bin/env bash
set -euo pipefail
dir=$(cd "$(dirname "$0")" && pwd)
input=$(realpath "$1")
sector=$2
cutoff=$3
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if (( cutoff >= 10 )); then
    if python3 "$dir/pairs.py" "$input" "$sector" "$cutoff" > "$tmp/positive"; then
        cat "$tmp/positive"
        exit 0
    fi
fi
python3 "$dir/prepare.py" "$input" "$sector" "$tmp/sector.dat"
g++ -std=c++17 -O3 -march=native -fopenmp "$dir/search.cpp" -o "$tmp/search"
export OMP_NUM_THREADS=${QD_THREADS:-1}
"$tmp/search" "$cutoff" < "$tmp/sector.dat"
