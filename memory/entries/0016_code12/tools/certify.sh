#!/usr/bin/env bash
set -euo pipefail
base=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
res=$(python3 "$base/prep.py" "$1" "$2" "$3" "$tmp/data")
if [[ -n "$res" ]]; then echo "$res"; exit 0; fi
w=$3
export OMP_NUM_THREADS=${QD_THREADS:-48}
unset CHAIN_LOWER EXACT_FIBRE FIBRE_MIN LOW_ENGINE WIDE_GROUPS TRACK_UPPER AUDIT_STRIP SHARDS PART ONLYSIDE ONLYMASK PROFILE WIN_INSPECT ROW GROUP EXTRA DIMCUT NOCOEF VBIAS KB BANK_SAMPLE CAPS PAIR_CUT PAIR_OUTPUT PLANE_SHARDS PLANE_PART BAD_INPUT BAD_OUTPUT PLANE_PHASE MONO_BASE BANK_BUDGET BLOCK_COST SOFT_FUEL
build(){
    local prog=$1 stale=0 dep
    for dep in "$base/$prog.cpp" "$base/common.hpp" "$base/pure.cpp" "$base/fastinfo.hpp" "$base/shrink.hpp" "$base/sparse.hpp" "$base/fibres.hpp" "$base/pairjoin.hpp" "$base/homogeneous.hpp" "$base/vroot.hpp" "$base/blockinfo.hpp" "$base/onesparse.hpp" "$base/joinhalf.hpp" "$base/stripinfo.hpp"; do
        if [[ ! -x "$base/$prog" || "$dep" -nt "$base/$prog" ]]; then stale=1; fi
    done
    if ((stale)); then
        g++ -O3 -march=native -std=c++17 -fopenmp "$base/$prog.cpp" -o "$tmp/$prog"
        cp "$tmp/$prog" "$base/$prog.build.$$"
        mv "$base/$prog.build.$$" "$base/$prog"
    fi
}
positive(){
    if [[ "$1" == *WITNESS* ]]; then echo "$1"; exit 0; fi
}
build mixed
res=$("$base/mixed" "$tmp/data" "$w")
positive "$res"
[[ "$res" == '{"status":"EXCLUDED"}' ]]
if ((w<=23)); then
    build pure
    args=(3)
    if ((w>=12)); then args+=(4); fi
    python3 "$base/maskgen.py" "$tmp/bank" "${args[@]}"
    "$base/pure" "$tmp/data" "$w" "$tmp/bank"
elif ((w<=30)); then
    build planes
    args=(3 4 1)
    if ((w>25)); then args+=(0); fi
    if ((w>26)); then args=(3 4 1 2 0); fi
    python3 "$base/maskgen.py" "$tmp/bank" "${args[@]}"
    if ((w==30)); then export BANK_BUDGET=650000 BLOCK_COST=2000000; fi
    "$base/planes" "$tmp/data" "$w" "$tmp/bank" 64 0
elif ((w==31)); then
    for prog in planes refine pending tail_filter flats3 cross_domains vcross window; do build "$prog"; done
    python3 "$base/replay31.py" "$tmp/data" "$tmp"
elif ((w<=33)); then
    build planes
    build refine
    build pending
    python3 "$base/maskgen.py" "$tmp/bank" 4 7 1 2 0
    export BANK_BUDGET=1000000 SOFT_FUEL=300
    for row in 0 1 2; do
        res=$(BAD_OUTPUT="$tmp/initial" PLANE_PHASE=bank "$base/planes" "$tmp/data" "$w" "$tmp/bank" 73 "$row")
        positive "$res"
        [[ "$res" == BANK_COMPLETE ]]
        res=$("$base/refine" "$tmp/data" "$w" "$tmp/initial" "$tmp/hard" 73 9000 0.36)
        positive "$res"
        [[ "$res" == REFINED ]]
        res=$(BAD_INPUT="$tmp/hard" PLANE_PHASE=planes PAIR_CUT=54 PAIR_OUTPUT="$tmp/tail" "$base/planes" "$tmp/data" "$w" "$tmp/bank" 73 "$row")
        positive "$res"
        if [[ "$res" == PENDING_PLANES ]]; then
            caps=(-1 -1 -1)
            for ((f=0; f<row; f++)); do caps[f]=$((2*(w-31))); done
            res=$("$base/pending" "$tmp/data" "$w" "$tmp/tail" "$row" "${caps[@]}")
            positive "$res"
            [[ "$res" == '{"status":"EXCLUDED"}' ]]
        else
            [[ "$res" == PLANES_COMPLETE ]]
        fi
        res=$(BAD_INPUT="$tmp/hard" PLANE_PHASE=single "$base/planes" "$tmp/data" "$w" "$tmp/bank" 73 "$row")
        positive "$res"
        [[ "$res" == SINGLES_COMPLETE ]]
    done
    if ((w==32)); then
        python3 "$base/maskgen.py" "$tmp/small" 3 4 1 0
        res=$("$base/planes" "$tmp/data" "$w" "$tmp/small" 180 0 7 1 2)
    else
        build window
        python3 "$base/maskgen.py" "$tmp/small" 3 4
        res=$("$base/window" "$tmp/data" "$w" "$tmp/small" "$((2*(w-31)))" 7 3 0 1 3)
    fi
    positive "$res"
    [[ "$res" == SPARSE_EXCLUDED ]]
    echo '{"status":"EXCLUDED"}'

else
    build pure
    # With no verified upper proposal, recursively shorten the full factor using the occupied-time cover.
    "$base/pure" "$tmp/data" "$w" direct
fi
