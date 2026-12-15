#!/usr/bin/env bash
set -euo pipefail
dir=$(cd "$(dirname "$0")" && pwd)
source=$(realpath "$1")
sector=$2
cutoff=$3
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
export OMP_NUM_THREADS=${QD_THREADS:-1}
export OPENBLAS_NUM_THREADS=1
if (( cutoff >= 50 )); then
    if python3 "$dir/quick.py" "$source" "$sector" "$cutoff" >positive.json && test -s positive.json; then
        cat positive.json
        exit 0
    fi
fi
python3 "$dir/prep_cert.py" "$source" "$sector" sector.dat
g++ -std=c++17 -O3 -march=native -fopenmp -DDEPTH=2 -DGAP=4 -DHGAP=2 "$dir/solver.cpp" -o solver
unset SHARDS SHARD GMIN GMAX
if (( cutoff > 10 )) && python3 -c 'import json,sys;c=json.load(open(sys.argv[1]));sys.exit(len(c["hx"])==len(c["hz"]))' "$source"; then
    ./solver 10 <sector.dat >small.json
    if grep -q WITNESS small.json; then cat small.json; exit 0; fi
fi
./solver "$cutoff" <sector.dat
