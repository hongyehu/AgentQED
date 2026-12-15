#!/usr/bin/env bash
# Launcher for the agent's utility kit.
HERE="$(cd "$(dirname "$(readlink -f "$0")")/.." && pwd)"
PYTHONPATH="$HERE/lib${PYTHONPATH:+:$PYTHONPATH}" exec python3 "$HERE/kitcli.py" "$@"
