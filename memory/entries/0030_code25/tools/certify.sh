#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 3 ]]; then
    echo "Usage: bash certify.sh CODE.json X|Z CUTOFF" >&2
    exit 2
fi
dir=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export OMP_NUM_THREADS=${QD_THREADS:-1}
python3 "$dir/prepare.py" "$1" "$2" > "$tmp/sector"
g++ -std=c++17 -O3 -march=native -fopenmp "$dir/prefix.cpp" -o "$tmp/prefix"
"$tmp/prefix" "$3" < "$tmp/sector"
