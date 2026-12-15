"""Shared configuration of the solver harness.

The harness has two sides:

* the driver, which starts the agent CLI and talks to its model provider; it computes nothing;
* the compute side, where every command of the agent runs, inside a sandbox, and where the
  harness verifies and checks the agent's results.

Both sides can be the same machine (the default, ``AGENTDIST_HOST=local``) or the compute side can
be another machine reached over SSH (``AGENTDIST_HOST=<ssh alias>``, with ``AGENTDIST_REMOTE_ROOT``
the absolute path of a copy of this ``solver/`` folder on that machine).
"""
import os
from pathlib import Path


def _env(*names, default=None):
    for name in names:
        value = os.environ.get(name)
        if value:
            return value
    return default


# Root of whichever copy of the solver this file lives in (driver copy or compute-side copy).
ROOT = Path(__file__).resolve().parent.parent

# "local": the compute side is this machine.  Anything else is an SSH destination.
REMOTE_HOST = _env("AGENTDIST_HOST", "QEDBENCH_HOST", default="local")
LOCAL = REMOTE_HOST in ("local", "")

# Where the solver lives on the compute side.  For local runs this is this very folder.
REMOTE_ROOT = str(ROOT) if LOCAL else _env("AGENTDIST_REMOTE_ROOT", "QEDBENCH_REMOTE_ROOT", default="")

# Default number of CPU cores the agent's programs may use.
DEFAULT_THREADS = int(_env("AGENTDIST_THREADS", "QEDBENCH_THREADS", default=str(min(os.cpu_count() or 8, 48))))

# Sandbox for the agent's commands: "landlock" (Linux, kernel 6.7+, no root needed) or "none".
# Default: landlock on Linux, none elsewhere (see solver/README.md before using "none").
SANDBOX = _env("AGENTDIST_SANDBOX", default="")

# Sub-directories (relative to ROOT on the compute side).
CODES_DIR = "codes"
RESULTS_DIR = "results"
AI_RUNS_DIR = "runs/ai"
AI_VENV = ".venv-ai"

# Strings that must never show up in what the agent runs or reads (existing distance solvers).
FORBIDDEN_PATTERNS = ("qedist", "cssdist", "yeon-lee")


def require_remote_root():
    if not LOCAL and not REMOTE_ROOT:
        raise SystemExit(f"AGENTDIST_HOST={REMOTE_HOST} needs AGENTDIST_REMOTE_ROOT: the absolute path of the solver "
                         f"folder on that machine (see solver/README.md)")
    return REMOTE_ROOT
