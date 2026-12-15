#!/usr/bin/env bash
# Launcher for the qd toolbox (python -m qdtools.cli).
HERE="$(cd "$(dirname "$(readlink -f "$0")")/.." && pwd)"
PYTHONPATH="$HERE${PYTHONPATH:+:$PYTHONPATH}" exec python3 -m qdtools.cli "$@"
