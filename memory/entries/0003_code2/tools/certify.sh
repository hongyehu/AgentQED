#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 3 || ! $2 =~ ^[XZ]$ || ! $3 =~ ^[0-9]+$ ]]; then
    echo 'usage: bash certify.sh <code.json> <X|Z> <cutoff>' >&2
    exit 2
fi
src=$(cd -- "$(dirname -- "$0")" && pwd)
code=$(realpath -- "$1")
sector=$2
cutoff=$((10#$3))
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
cache="$src/.build"
mkdir -p "$cache"
compile() {
    local source=$1 name=$2 digest stage
    shift 2
    digest=$(sha256sum "$source" | cut -d' ' -f1)
    binary="$cache/$name-$digest"
    if [[ ! -x "$binary" ]]; then
        stage=$(mktemp "$cache/stage-XXXXXX")
        g++ -O3 -march=native -std=c++17 -pthread -fopenmp "$@" "$source" -o "$stage"
        mv -f "$stage" "$binary"
    fi
}
export OMP_NUM_THREADS=${QD_THREADS:-48}
export OMP_STACKSIZE=${OMP_STACKSIZE:-32M}
if ! python3 "$src/prep.py" "$code" "$sector" grid; then
    # A control presented in the opposite sector can have incomplete syndrome lines.
    compile "$src/generic.cpp" generic
    kit export "$code" --sector "$sector" -o generic-input >/dev/null
    "$binary" generic-input "$cutoff"
    exit
fi
lift=$(python3 -c "import struct;print(struct.unpack('=I',open('grid','rb').read(4))[0]//512)")
((cutoff > 512*lift)) && cutoff=$((512*lift))
if ((cutoff >= 64)); then
    # A verified box resolves large positive cutoffs immediately; otherwise continue exhaustively.
    ln -s "$code" code.json
    if python3 "$src/geometry.py" --first "$sector" "$cutoff" > box-result 2>box-diagnostics && grep -q '"status": "WITNESS"' box-result; then
        cat box-result
        exit 0
    fi
fi
capacity=64
while (( capacity <= cutoff )); do capacity=$((capacity*2)); done
compile "$src/fast.cpp" "fast-${lift}-${capacity}" "-DLIFT=$lift" "-DCAPACITY=$capacity"
"$binary" "$sector" "$cutoff" 3 grid | tee report
python3 - "$code" "$sector" "$cutoff" <<'PY'
import json, pathlib, subprocess, sys
code, sector, cutoff = sys.argv[1:]
verdict = pathlib.Path('report').read_text().splitlines()[-1]
if verdict == f'EXCLUDED {sector} {cutoff} ALL':
    print(json.dumps({'status':'EXCLUDED'}))
else:
    assert verdict == f'WITNESS {sector} {cutoff} ALL'
    hit = pathlib.Path('hit' + sector)
    support = sorted(json.loads(hit.read_text()))
    verify = json.loads(subprocess.check_output(['kit','verify',code,'--sector',sector,'--support','@'+str(hit)]))
    assert verify['nontrivial_logical'] and verify['weight'] == len(set(support)) == len(support) <= int(cutoff)
    print(json.dumps({'status':'WITNESS','weight':len(support),'support':support}))
PY
