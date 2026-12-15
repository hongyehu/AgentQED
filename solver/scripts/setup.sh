#!/usr/bin/env bash
# Build everything the solver needs on the compute side.  Run from the solver folder:
#   bash scripts/setup.sh            (or: python3 -m agentdist setup, which also works for an SSH compute host)
# Builds the Landlock sandbox launcher (Linux), the agent's Python environment (.venv-ai), the reference
# engine (aitools/) and the agent's utility kit (agentkit/).  Needs internet once, for the Python packages.
# Idempotent: safe to run again.
set -euo pipefail
cd "$(dirname "$0")/.."

if [ "$(uname -s)" = "Linux" ]; then
  echo "== sandbox launcher (Landlock)"
  gcc -O2 -Wall -o sandbox/llbox sandbox/llbox.c
  if sandbox/llbox --ro /usr --ro /bin --ro /lib --ro /lib64 -- /bin/true; then
    echo "   Landlock works on this kernel"
  else
    echo "   WARNING: Landlock is not usable here (kernel 6.7+ is needed); runs need --sandbox none" >&2
  fi
else
  echo "== not Linux: no Landlock sandbox; runs will use --sandbox none (see README)"
fi

echo "== the agent's Python environment (.venv-ai)"
PACKAGES="numpy scipy sympy networkx python-sat igraph ldpc numba galois highspy"
if command -v uv >/dev/null 2>&1; then
  [ -d .venv-ai ] || uv venv --quiet --python "$(command -v python3)" .venv-ai
  uv pip install --quiet --link-mode copy --python .venv-ai/bin/python $PACKAGES
else
  [ -d .venv-ai ] || python3 -m venv .venv-ai
  .venv-ai/bin/python -m pip install --quiet --upgrade pip
  .venv-ai/bin/python -m pip install --quiet $PACKAGES
fi
if .venv-ai/bin/python -c "import cssdist" 2>/dev/null; then
  echo "ERROR: an existing distance solver (cssdist) is installed in the agent's environment" >&2; exit 1
fi

echo "== reference engine (aitools; used by the post-run checks, never shown to the agent)"
make -C aitools -j4

echo "== the agent's utility kit (analysis utilities only, no solver)"
bash agentkit/build.sh

mkdir -p codes/uploads results runs/ai runs/local runs/agentdist
echo "== setup complete; check it with:  python3 -m agentdist doctor  and  python3 -m agentdist selftest"
