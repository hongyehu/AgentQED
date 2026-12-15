"""How the driver reaches the compute side: this machine, or an SSH host.

Every place that used to call ssh/scp/rsync goes through these few functions, so the same
harness runs on one Linux machine (AGENTDIST_HOST=local, the default) or with the agent CLI on a
laptop and the computation on a server (AGENTDIST_HOST=<ssh alias>).
"""
import shlex
import shutil
import subprocess
import sys
from pathlib import Path

from . import config

SSH = ["ssh", "-o", "BatchMode=yes", "-o", "ControlMaster=auto", "-o", "ControlPersist=600",
       "-o", "ControlPath=~/.ssh/agentdist-%C"]


def root():
    """Absolute path of the solver folder on the compute side."""
    return config.require_remote_root()


def python():
    """The Python that runs the harness on the compute side (stdlib only is needed)."""
    return sys.executable if config.LOCAL else "python3"


def argv(command):
    """argv that runs a bash command line in the solver folder on the compute side."""
    full = f"cd {shlex.quote(root())} && {command}"
    if config.LOCAL:
        return ["bash", "-c", full]
    return SSH + [config.REMOTE_HOST, full]


def shell(command, stdin=None, timeout=None, check=True, capture=True):
    """Run a command in the solver folder on the compute side.  Returns the CompletedProcess."""
    feed = {"input": stdin} if stdin is not None else {"stdin": subprocess.DEVNULL}
    proc = subprocess.run(argv(command), text=True, timeout=timeout, capture_output=capture, **feed)
    if check and proc.returncode != 0:
        detail = (proc.stderr or "").strip()[-2000:] if capture else ""
        raise RuntimeError(f"command failed on the compute side ({command.split()[0]} ...): {detail}")
    return proc


def exists(relative):
    return shell(f"test -e {shlex.quote(relative)}", check=False).returncode == 0


def put_file(local, relative):
    """Copy a local file to <root>/<relative> on the compute side."""
    local = Path(local).resolve()
    if config.LOCAL:
        target = Path(root()) / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        if local != target.resolve():
            shutil.copyfile(local, target)
        return
    shell(f"mkdir -p {shlex.quote(str(Path(relative).parent))}")
    subprocess.run(["scp", "-q", "-o", "ControlPath=~/.ssh/agentdist-%C", str(local),
                    f"{config.REMOTE_HOST}:{root()}/{relative}"], check=True)


def push_dir(local, relative, delete=True, excludes=("__pycache__",)):
    """Mirror a local folder to <root>/<relative> on the compute side (no-op if it is the same folder)."""
    local = Path(local).resolve()
    if config.LOCAL and (Path(root()) / relative).resolve() == local:
        return
    flags = ["-az"] + (["--delete"] if delete else []) + [f"--exclude={item}" for item in excludes]
    if config.LOCAL:
        target = Path(root()) / relative
        target.mkdir(parents=True, exist_ok=True)
        subprocess.run(["rsync", *flags, str(local) + "/", str(target) + "/"], check=True)
        return
    shell(f"mkdir -p {shlex.quote(relative)}")
    subprocess.run(["rsync", *flags, "-e", " ".join(SSH), str(local) + "/",
                    f"{config.REMOTE_HOST}:{root()}/{relative}/"], check=True)


def pull_dir(relative, local, extra=()):
    """Copy <root>/<relative>/ from the compute side into a local folder."""
    Path(local).mkdir(parents=True, exist_ok=True)
    source = f"{root()}/{relative}/" if config.LOCAL else f"{config.REMOTE_HOST}:{root()}/{relative}/"
    command = ["rsync", "-az", *extra] + ([] if config.LOCAL else ["-e", " ".join(SSH)])
    return subprocess.run(command + [source, str(local) + "/"], check=False).returncode


def bridge_command():
    """argv the MCP bridge uses to run one sandboxed operation on the compute side (JSON on stdin)."""
    script = f"{root()}/qedbench/remote_exec.py"
    if config.LOCAL:
        return [sys.executable, script]
    return SSH + [config.REMOTE_HOST, f"python3 {shlex.quote(script)}"]


def describe():
    return "this machine" if config.LOCAL else f"{config.REMOTE_HOST}:{root()}"
