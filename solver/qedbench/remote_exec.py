#!/usr/bin/env python3
"""Compute side of the agent bridge: run ONE sandboxed operation for an agent run.

Reads a JSON request on stdin and writes a JSON response on stdout.

    {"run_id": "...", "op": "run",   "command": "...", "timeout_s": 600}
    {"run_id": "...", "op": "write", "path": "rel/path", "content": "..."}
    {"run_id": "...", "op": "read",  "path": "rel/path", "max_bytes": 20000}

With the Landlock sandbox (sandbox/llbox, Linux) commands can read the agent's
Python environment, its utility kit and system libraries, write only inside the
run's work directory, and cannot open TCP connections; the harness, the result
store and the rest of the home directory are invisible.  With sandbox "none"
(opt-in, for machines without Landlock) the command only runs in the work
directory with a reduced environment and is NOT isolated.  Wall and CPU time are
measured here, on the machine that does the computing, so that transit time can
be excluded later.
"""
import json
import os
import re
import resource
import signal
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FORBIDDEN = re.compile(r"qedist|cssdist|yeon-lee", re.IGNORECASE)
RUN_ID = re.compile(r"^[A-Za-z0-9_.-]{1,80}$")
MAX_TEXT = 16000


def forbidden(text):
    """True if the text mentions QEDist, ignoring this repository's own path."""
    return bool(FORBIDDEN.search(text.replace(str(ROOT), "<root>").replace(ROOT.name, "<repo>")))


def clip(text, limit=MAX_TEXT):
    if len(text) <= limit:
        return text
    half = limit // 2
    return text[:half] + f"\n...[{len(text) - limit} characters omitted]...\n" + text[-half:]


def sandbox_kind(meta=None):
    """"landlock" or "none", as chosen when the run was prepared (see qedbench/config.py)."""
    kind = (meta or {}).get("sandbox_kind") or os.environ.get("AGENTDIST_SANDBOX") or (
        "landlock" if sys.platform.startswith("linux") else "none")
    if kind not in ("landlock", "none"):
        raise ValueError(f"unknown sandbox {kind!r}: use landlock or none")
    return kind


def sandbox_argv(work, command, net=False, mode="toolbox", sandbox="landlock"):
    if sandbox == "none":  # no isolation: the command simply runs in the work directory
        return ["/bin/bash", "-c", command]
    box = [str(ROOT / "sandbox" / "llbox")]
    for path in (work, "/dev/null", "/dev/zero", "/dev/full", "/dev/tty", "/dev/shm"):
        box += ["--rw", str(path)]
    readable = [ROOT / ".venv-ai", "/usr", "/lib", "/lib32", "/lib64", "/bin", "/sbin", "/etc", "/proc",
                "/sys/devices/system/cpu", "/sys/devices/system/node", "/dev/urandom", "/dev/random", "/opt"]
    if mode == "toolbox":  # the full qd toolbox, solvers included
        readable.append(ROOT / "aitools")
    elif mode == "kit":    # analysis utilities only (agentkit/), no solver
        readable.append(ROOT / "agentkit")
    for path in readable:
        box += ["--ro", str(path)]
    if net:
        box.append("--net")
    return box + ["--", "/bin/bash", "-c", command]


def sandbox_env(work, threads, mode="toolbox"):
    venv = ROOT / ".venv-ai"
    tools = {"toolbox": f"{ROOT}/aitools/bin:", "kit": f"{ROOT}/agentkit/bin:"}.get(mode, "")
    env = {
        "PATH": f"{venv}/bin:{tools}/usr/local/bin:/usr/bin:/bin" + (":/opt/homebrew/bin" if sys.platform == "darwin" else ""),
        "VIRTUAL_ENV": str(venv),
        "HOME": str(work),
        "TMPDIR": str(work / ".tmp"),
        "LANG": "C.UTF-8",
        "LC_ALL": "C.UTF-8",
        "TERM": "dumb",
        "PYTHONUNBUFFERED": "1",
        "NCORES": str(threads),
        "OMP_NUM_THREADS": str(threads),
        "OPENBLAS_NUM_THREADS": "1",
        "MKL_NUM_THREADS": "1",
        "NUMBA_NUM_THREADS": str(threads),
        # A dead proxy: belt and braces on top of the Landlock TCP block.
        "http_proxy": "http://127.0.0.1:9", "https_proxy": "http://127.0.0.1:9",
        "PIP_NO_INDEX": "1",
    }
    if mode == "toolbox":
        env.update(QD_THREADS=str(threads), QD_TOOLS=str(ROOT / "aitools"))
    elif mode == "kit":
        env.update(QD_THREADS=str(threads), KIT=str(ROOT / "agentkit"))
    return env


def run_mode(meta):
    """Which tools a run's sandbox exposes: "bare", "toolbox" or "kit"."""
    return meta.get("mode") or ("bare" if meta.get("bare") else "toolbox")


def op_run(run, work, request, meta):
    command = request["command"]
    timeout = float(min(max(request.get("timeout_s", 600), 1), meta.get("max_command_s", 7200)))
    threads = int(meta.get("threads", 32))
    (work / ".tmp").mkdir(exist_ok=True)
    seq = request["seq"]
    out_path, err_path = run / "logs" / f"{seq:04d}.out", run / "logs" / f"{seq:04d}.err"
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    start = time.monotonic()
    timed_out = False
    with open(out_path, "wb") as out, open(err_path, "wb") as err:
        mode = run_mode(meta)
        proc = subprocess.Popen(sandbox_argv(work, command, mode=mode, sandbox=sandbox_kind(meta)), cwd=work,
                                env=sandbox_env(work, threads, mode),
                                stdin=subprocess.DEVNULL, stdout=out, stderr=err, start_new_session=True)
        # If the agent is stopped mid-command, finalize uses this to kill and account for it.
        (run / "current.json").write_text(json.dumps({"pgid": proc.pid, "epoch": time.time(), "seq": seq,
                                                        "command": command}))
        try:
            code = proc.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            timed_out = True
            code = -9
        # No background survivors: their compute time would escape the clock.
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        proc.wait()
    (run / "current.json").unlink(missing_ok=True)
    wall = time.monotonic() - start
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    cpu = (after.ru_utime - before.ru_utime) + (after.ru_stime - before.ru_stime)
    stdout = out_path.read_text(errors="replace")
    stderr = err_path.read_text(errors="replace")
    response = {"exit_code": code, "timed_out": timed_out, "wall_s": round(wall, 4), "cpu_s": round(cpu, 4),
                "stdout": clip(stdout), "stderr": clip(stderr, MAX_TEXT // 4)}
    audit = {"command": command, "timeout_s": timeout, "stdout_bytes": len(stdout), "stderr_bytes": len(stderr),
             "forbidden_hit": forbidden(command) or forbidden(stdout) or forbidden(stderr)}
    return response, audit


def inside(work, relative):
    target = (work / relative).resolve()
    if target != work and work not in target.parents:
        raise ValueError("path escapes the work directory")
    return target


def op_write(run, work, request, meta):
    target = inside(work, request["path"])
    target.parent.mkdir(parents=True, exist_ok=True)
    content = request["content"]
    target.write_text(content)
    return ({"exit_code": 0, "wall_s": 0.0, "cpu_s": 0.0, "bytes": len(content.encode())},
            {"path": request["path"], "bytes": len(content.encode()),
             "forbidden_hit": forbidden(content)})


def op_read(run, work, request, meta):
    target = inside(work, request["path"])
    limit = int(request.get("max_bytes", MAX_TEXT))
    data = target.read_bytes()
    text = data[:limit].decode(errors="replace")
    return ({"exit_code": 0, "wall_s": 0.0, "cpu_s": 0.0, "content": text, "truncated": len(data) > limit,
             "total_bytes": len(data)},
            {"path": request["path"], "forbidden_hit": forbidden(text)})


def apply_affinity():
    """Pin this process and its children to the cores listed in runs/_cpu_affinity_agent (e.g. "0-47").

    Optional: keeps agent runs and other timed jobs on separate cores of a shared machine.  No file, no pinning.
    """
    path = ROOT / "runs" / "_cpu_affinity_agent"
    if not path.is_file() or not hasattr(os, "sched_setaffinity"):
        return None
    cpus = set()
    for part in path.read_text().strip().split(","):
        low, _, high = part.partition("-")
        cpus.update(range(int(low), int(high or low) + 1))
    os.sched_setaffinity(0, cpus)
    return sorted(cpus)


def main():
    apply_affinity()
    request = json.loads(sys.stdin.read())
    run_id = request.get("run_id", "")
    if not RUN_ID.match(run_id):
        raise SystemExit("invalid run id")
    run = ROOT / "runs" / "ai" / run_id
    work = (run / "work").resolve()
    if not work.is_dir():
        raise SystemExit(f"unknown run {run_id}")
    meta = json.loads((run / "meta.json").read_text())
    (run / "logs").mkdir(exist_ok=True)
    audit_path = run / "audit.jsonl"
    request["seq"] = sum(1 for _ in open(audit_path)) if audit_path.exists() else 0
    started = time.time()
    try:
        response, audit = {"run": op_run, "write": op_write, "read": op_read}[request["op"]](run, work, request, meta)
    except Exception as error:  # report, never crash the bridge
        response, audit = {"exit_code": 1, "wall_s": 0.0, "cpu_s": 0.0, "error": f"{type(error).__name__}: {error}"}, {}
    response["seq"] = request["seq"]
    with open(audit_path, "a") as handle:
        handle.write(json.dumps({"seq": request["seq"], "op": request["op"], "epoch": started,
                                 "exit_code": response.get("exit_code"), "wall_s": response.get("wall_s"),
                                 "cpu_s": response.get("cpu_s"), **audit}) + "\n")
    sys.stdout.write(json.dumps(response))


if __name__ == "__main__":
    main()
