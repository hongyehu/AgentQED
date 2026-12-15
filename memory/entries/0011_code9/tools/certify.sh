#!/usr/bin/env bash
set -eu
base=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
result=$(python3 "$base/prepare.py" "$1" "$2" "$3" "$tmp/data")
if [ -n "$result" ]; then
  echo "$result"
  exit 0
fi
if [ ! -x "$base/slices" ] || [ "$base/slices.cpp" -nt "$base/slices" ] || [ "$base/filters.hpp" -nt "$base/slices" ]; then
  g++ -std=c++17 -O3 -march=native -fopenmp "$base/slices.cpp" -o "$tmp/slices"
  cp "$tmp/slices" "$base/slices.build.$$"
  mv "$base/slices.build.$$" "$base/slices"
fi
OMP_NUM_THREADS=${QD_THREADS:-48} "$base/slices" "$tmp/data" "$3"
