#!/usr/bin/env bash
set -euo pipefail
dir=$(cd "$(dirname "$0")" && pwd)
source=$(realpath "$1")
sector=$2
cutoff=$3
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export OMP_NUM_THREADS=${QD_THREADS:-1}
unset SHARDS SHARD
python3 "$dir/prep_cert.py" "$source" "$sector" "$tmp/sector.dat"
if (( cutoff >= 24 )) && test -s "$dir/templates.json"; then
    if python3 "$dir/patch_witness.py" "$source" "$sector" "$cutoff" >"$tmp/positive"; then
        cat "$tmp/positive"
        exit 0
    fi
fi
cd "$tmp"
if (( cutoff >= 24 && cutoff <= 33 )) && python3 - "$source" "$sector" <<'PY'
import json,sys
c=json.load(open(sys.argv[1]));rows=c["hx" if sys.argv[2]=="Z" else "hz"]
pars=list(map(int,open("sector.dat").readline().split()))
if pars[0]!=1068 or pars[1]!=356 or pars[3:]!=[89,1]:sys.exit(1)
if len(c['hx'])!=len(c['hz']):sys.exit(1)
for r in range(89):
    if set(rows[r])!={q//89*89+(q%89+r)%89 for q in rows[0]}:sys.exit(1)
PY
then
    g++ -std=c++17 -O3 -march=native -fopenmp "$dir/fused.cpp" -o solver
    python3 "$dir/complete_cover.py" ./solver sector.dat "$cutoff"
else
    g++ -std=c++17 -O3 -march=native -fopenmp -DDEPTH=2 -DGAP=4 -DHGAP=2 "$dir/quota.cpp" -o solver
    if (( cutoff > 12 )) && python3 -c 'import sys,json;c=json.load(open(sys.argv[1]));sys.exit(len(c["hx"])==len(c["hz"]))' "$source"; then
        ./solver 12 <sector.dat >trial.json
        if grep -q WITNESS trial.json; then cat trial.json; exit 0; fi
    fi
    ./solver "$cutoff" <sector.dat
fi
