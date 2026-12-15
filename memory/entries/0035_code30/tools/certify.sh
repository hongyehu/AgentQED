#!/bin/bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
code=$(realpath "$1"); sector=$2; cutoff=$3
cd "$here"
if [[ ! -x patches || patches.cpp -nt patches || cover.hpp -nt patches || decode.hpp -nt patches || metric.hpp -nt patches ]]; then
    build=$(mktemp ./patches.XXXXXX)
    g++ -O3 -march=native -std=c++17 -fopenmp patches.cpp -o "$build"
    mv "$build" patches
fi
data=$(mktemp)
trap 'rm -f "$data"' EXIT
if (( cutoff >= 45 )); then
    python3 wide.py "$code" "$sector" "$cutoff"
else
    python3 prepare.py "$code" "$sector" > "$data"
    read -r n layers dual < "$data"
    if (( dual > 64 )); then
        python3 wide.py "$code" "$sector" "$cutoff"
    elif (( layers == 16 && cutoff >= 15 && cutoff <= 26 )); then
        ./patches "$cutoff" "${QD_THREADS:-48}" 8 8 < "$data"
    else
        ./patches "$cutoff" "${QD_THREADS:-48}" < "$data"
    fi
fi
