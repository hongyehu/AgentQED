#!/usr/bin/env bash
set -euo pipefail
[ "$#" -eq 3 ]
dir=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export OMP_NUM_THREADS=${QD_THREADS:-1}
if (( $3 >= 90 )); then
    mkdir "$tmp/quotient"
    hit=$(python3 "$dir/quotient_positive.py" "$1" "$2" "$3" "$tmp/quotient")
    if [[ -n "$hit" ]]; then echo "$hit"; exit 0; fi
    hit=$(python3 "$dir/positive.py" "$1" "$2" "$3")
    if [[ -n "$hit" ]]; then echo "$hit"; exit 0; fi
fi
python3 "$dir/prep_cert.py" "$1" "$2" "$tmp/sector"
g++ -O3 -march=native -std=c++17 -fopenmp "$dir/search.cpp" -o "$tmp/search"
if (( $3 > 6 )); then
    read -r n checks stabilizers moves < "$tmp/sector"
    if (( stabilizers < checks )); then
        hit=$("$tmp/search" 6 < "$tmp/sector")
        if [[ "$hit" == *WITNESS* ]]; then echo "$hit"; exit 0; fi
    fi
fi
"$tmp/search" "$3" < "$tmp/sector"
