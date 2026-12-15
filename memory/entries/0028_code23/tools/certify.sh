#!/usr/bin/env bash
set -euo pipefail
base=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=${QD_THREADS:-48}
python3 "$base/prepare.py" "$1" "$2" > "$work/input"
if [[ ! -x "$base/layer_search" || "$base/layer_search.cpp" -nt "$base/layer_search" ]]; then
  g++ -std=c++17 -O3 -march=native -fopenmp "$base/layer_search.cpp" -o "$work/search"
  mv "$work/search" "$base/layer_search"
fi
"$base/layer_search" "$3" < "$work/input"
