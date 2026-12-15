#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
input=$1
sector=$2
cutoff=$3
tmpdir=$(mktemp -d)
trap 'rm -rf "$tmpdir"' EXIT
python3 "$here/prepare.py" "$input" "$sector" "$tmpdir/sector.dat"
g++ -O3 -std=c++17 -march=native -fopenmp "$here/fast.cpp" -o "$tmpdir/search"
export OMP_NUM_THREADS=${QD_THREADS:-48}
unset POLYGON_CANDIDATE
if (( cutoff >= 24 )); then
    python3 "$here/minors.py" "$input" "$sector" "$cutoff" > "$tmpdir/minor.json"
    if [[ -s "$tmpdir/minor.json" ]]; then
        python3 -c 'import json,sys; print(*json.load(open(sys.argv[1]))["support"])' "$tmpdir/minor.json" > "$tmpdir/positions"
        export POLYGON_CANDIDATE="$tmpdir/positions"
    fi
fi
"$tmpdir/search" "$cutoff" < "$tmpdir/sector.dat"
