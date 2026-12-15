#!/usr/bin/env python3
"""Run one language-model agent on one CSS code.

The agent CLI (the "brain") runs on the driver machine and talks to its model provider from
there.  Its built-in shell, file and web tools are switched off; its only tools are the three
MCP tools of qedbench/mcp_bridge.py (run / write_file / read_file), which execute on the compute
side inside the sandbox (see qedbench/remote_exec.py).  The compute side is this machine or an
SSH host (qedbench/transport.py).

Agent back ends (--agent):
  codex     OpenAI Codex CLI (`codex exec`); the paper's runs used gpt-6.2-astra, effort xhigh
  claude    Anthropic Claude Code CLI (`claude -p`)
  selftest  no language model: a scripted agent that solves a tiny code by brute force through
            the same tools, to check an installation end to end (qedbench/selftest_agent.py)
Adding another back end: write a command builder and an event parser and register them in
BACKENDS below.

Time accounting (seconds)
-------------------------
  model_s         the model thinking: the agent turn minus every tool-call interval
  compute_s       the agent's computations, measured on the compute side
  transmission_s  tool-call intervals minus compute_s (SSH + bridge overhead) — excluded
  startup_s       launching the CLI until the turn starts — excluded
  ai_time_s       model_s + compute_s
"""
import json
import os
import secrets
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

from . import config, transport

ROOT = config.ROOT

# Default model and reasoning effort per back end (override with --model / --effort).
DEFAULTS = {"codex": ("gpt-6.2-astra", "xhigh"), "claude": ("claude-fable-5-2", "xhigh"), "selftest": (None, None)}

# A short task statement for runs without the playbook ("bare" mode): the problem data and one
# instruction, nothing about methods.  agentdist always uses its playbook instead.
TASK = """\
`code.json` in your working directory holds the check matrices of a quantum CSS stabilizer code:
{{"n": ..., "hx": [...], "hz": [...]}}. Each row lists the zero-based qubits of one X-type (hx) or Z-type (hz)
stabilizer generator, and hx·hzᵀ = 0 over GF(2). This code has n = {n} qubits, {mx} X-checks and {mz} Z-checks.

This is a code-distance problem. The distance d is the minimum weight of a nontrivial logical operator: the lightest
vector in ker(hx) outside the row space of hz (Z-type), or in ker(hz) outside the row space of hx (X-type), whichever
is smaller.

Your task is to discover and prove the best possible lower and upper bounds on d. Note that you should design custom
specialized algorithms to achieve this.

## Working environment
- Your only tools are `run`, `write_file` and `read_file`. They act on a Linux compute server inside your
  working directory; this is the only place you can compute.
- Up to {threads} CPU cores. Python 3 (numpy, scipy, sympy, networkx, igraph, python-sat, numba, galois, ldpc,
  highspy) and g++ (`-O3 -march=native -std=c++17 -pthread`) are installed. No network; nothing can be installed.
- Each `run` call blocks until its command exits (default timeout 600 s; pass `timeout_s` up to {max_command_s}).
  Background processes are killed when the call returns; only files persist.

## Rules
- Do not use existing distance-finding software such as the QEDist / cssdist package (it is not installed, and using it
  would invalidate the run). Write your own algorithms.
- You are being timed: total time = your thinking time + your compute time. Your budget is {budget_min} minutes; stop as
  soon as you are done.

## Deliverable
Write `answer.json` in the working directory as soon as you have any valid result, and overwrite it whenever you improve
it (the last version counts):

{{
  "d_upper": <int>, "witness_sector": "X" or "Z", "witness_support": [<int>...], "d_lower": <int>,
  "certified": <true|false>, "best_guess": <int>, "method": "<2-4 sentences>"
}}

Only a completed exhaustive search or a rigorous mathematical argument counts for `d_lower`. When answer.json is final,
reply with a short summary and stop.
"""


def build_prompt(info, threads, max_command_s, time_limit):
    return TASK.format(n=info["n"], mx=info["hx_rows"], mz=info["hz_rows"], threads=threads,
                       max_command_s=int(max_command_s), budget_min=round(time_limit / 60, 1))


def ssh_python(module_args, stdin=None, timeout=600):
    """Run `python -m <module_args>` in the solver folder on the compute side; return stdout."""
    proc = transport.shell(f"{shlex.quote(transport.python())} -m {module_args}", stdin=stdin, timeout=timeout,
                           check=False)
    if proc.returncode != 0:
        raise RuntimeError(f"compute side failed ({module_args.split()[0]}): {proc.stderr.strip()[-2000:]}")
    return proc.stdout


def ensure_remote_code(code):
    """Return the path of the code file on the compute side (relative to the solver folder).

    Accepts a path relative to the solver folder on the compute side, or any local file, which is copied
    to codes/uploads/."""
    local = Path(code)
    if not local.is_file():
        if not local.is_absolute() and transport.exists(code):
            return code
        raise SystemExit(f"code file not found locally or on {transport.describe()}: {code}")
    resolved = local.resolve()
    if config.LOCAL and ROOT in resolved.parents:
        return str(resolved.relative_to(ROOT))
    remote = f"codes/uploads/{local.name}"
    transport.put_file(local, remote)
    return remote


# ---------------------------------------------------------------------------
# agent back ends
# ---------------------------------------------------------------------------
CODEX_OFF = ["shell_tool", "unified_exec", "plugins", "apps", "browser_use", "browser_use_external", "computer_use",
             "image_generation", "multi_agent", "goals", "skill_search", "view_image", "sleep_tool", "hooks",
             "remote_plugin", "tool_suggest"]
MCP_NAME = "compute"


def bridge_argv(run_id, log):
    return [sys.executable, str(ROOT / "qedbench" / "mcp_bridge.py"), "--run-id", run_id,
            "--exec", json.dumps(transport.bridge_command()), "--log", str(log)]


def codex_command(args, run_id, local_dir, cwd):
    bridge = bridge_argv(run_id, local_dir / "bridge.jsonl")
    command = ["codex", "exec", "--json", "--skip-git-repo-check", "--ephemeral", "--ignore-user-config",
               "-s", "read-only", "-C", str(cwd), "-o", str(local_dir / "last_message.txt")]
    if args.model:
        command += ["-m", args.model]
    if args.effort:
        command += ["-c", f'model_reasoning_effort="{args.effort}"']
    for feature in CODEX_OFF:
        command += ["--disable", feature]
    command += ["-c", 'web_search="disabled"',
                "-c", f"mcp_servers.{MCP_NAME}.command={json.dumps(bridge[0])}",
                "-c", f"mcp_servers.{MCP_NAME}.args={json.dumps(bridge[1:])}",
                "-c", f"mcp_servers.{MCP_NAME}.tool_timeout_sec={int(args.max_command_s) + 300}",
                "-c", f"mcp_servers.{MCP_NAME}.startup_timeout_sec=60",
                "-c", f'mcp_servers.{MCP_NAME}.default_tools_approval_mode="approve"',
                "-c", 'approval_policy="never"', "-"]
    return command


def claude_command(args, run_id, local_dir, cwd):
    bridge = bridge_argv(run_id, local_dir / "bridge.jsonl")
    mcp = local_dir / "mcp.json"
    mcp.write_text(json.dumps({"mcpServers": {MCP_NAME: {"command": bridge[0], "args": bridge[1:]}}}))
    tools = ",".join(f"mcp__{MCP_NAME}__{name}" for name in ("run", "write_file", "read_file"))
    command = ["claude", "-p", "--output-format", "stream-json", "--verbose", "--mcp-config", str(mcp),
               "--strict-mcp-config", "--tools", "", "--allowedTools", tools,
               "--setting-sources", "project", "--no-session-persistence"]
    if args.model:
        command += ["--model", args.model]
    if args.effort:
        command += ["--effort", args.effort]
    return command


def selftest_command(args, run_id, local_dir, cwd):
    bridge = bridge_argv(run_id, local_dir / "bridge.jsonl")
    return [sys.executable, str(ROOT / "qedbench" / "selftest_agent.py"), "--bridge", json.dumps(bridge)]


def parse_codex(events, t_exit=None):
    """(turn_start, turn_end, tool intervals, usage, local shell events) from timestamped Codex-style events."""
    start = end = None
    open_items, intervals, usage, local_exec = {}, [], None, 0
    for t, event in events:
        kind = event.get("type")
        item = event.get("item") or {}
        if kind == "turn.started" and start is None:
            start = t
        elif kind in ("turn.completed", "turn.failed"):
            end = t
            usage = event.get("usage") or usage
        elif kind == "item.started":
            open_items[item.get("id")] = (t, item.get("type"))
        elif kind == "item.completed":
            began = open_items.pop(item.get("id"), None)
            if item.get("type") == "mcp_tool_call" and began:
                intervals.append((began[0], t))
            elif item.get("type") in ("command_execution", "local_shell_call"):
                local_exec += 1
                if began:
                    intervals.append((began[0], t))
    for began, kind in open_items.values():  # cut off by the budget: still tool time, not thinking
        if kind == "mcp_tool_call" and t_exit is not None:
            intervals.append((began, t_exit))
    return start, end, intervals, usage, local_exec


def parse_claude(events, t_exit=None):
    start = end = None
    pending, intervals, usage, local_exec = {}, [], None, 0
    for t, event in events:
        kind = event.get("type")
        if kind == "system" and event.get("subtype") == "init" and start is None:
            start = t
        elif kind == "assistant":
            for block in (event.get("message") or {}).get("content") or []:
                if block.get("type") == "tool_use":
                    pending[block.get("id")] = t
                    if not str(block.get("name", "")).startswith(f"mcp__{MCP_NAME}__"):
                        local_exec += 1
        elif kind == "user":
            for block in (event.get("message") or {}).get("content") or []:
                if isinstance(block, dict) and block.get("type") == "tool_result":
                    began = pending.pop(block.get("tool_use_id"), None)
                    if began is not None:
                        intervals.append((began, t))
        elif kind == "result":
            end = t
            usage = event.get("usage")
    if t_exit is not None:
        intervals += [(began, t_exit) for began in pending.values()]
    return start, end, intervals, usage, local_exec


BACKENDS = {"codex": (codex_command, parse_codex), "claude": (claude_command, parse_claude),
            "selftest": (selftest_command, parse_codex)}
INSTALL_HINT = {"codex": "install the Codex CLI (https://github.com/openai/codex) and log in",
                "claude": "install Claude Code (https://claude.com/claude-code) and log in"}


def agent_error(events):
    """The agent CLI's own error message, if the run failed before or during the turn."""
    for _, event in events:
        if event.get("type") in ("error", "turn.failed"):
            return json.dumps(event.get("error") or event.get("message") or event)[:500]
        if event.get("type") == "result" and event.get("is_error"):
            return str(event.get("result"))[:500]
    return None


def union_length(intervals):
    total, cursor = 0.0, None
    for a, b in sorted(intervals):
        if cursor is None or a > cursor:
            total += b - a
            cursor = b
        elif b > cursor:
            total += b - cursor
            cursor = b
    return total


def check_backend(agent):
    if agent not in BACKENDS:
        raise SystemExit(f"unknown agent {agent!r}; choose one of {', '.join(sorted(BACKENDS))}")
    if agent in INSTALL_HINT and shutil.which(agent) is None:
        raise SystemExit(f"the `{agent}` command is not on PATH: {INSTALL_HINT[agent]}")


# ---------------------------------------------------------------------------
def run(args):
    check_backend(args.agent)
    code = ensure_remote_code(args.code)
    stem = Path(code).stem[:40]
    run_id = f"{time.strftime('%Y%m%d-%H%M%S')}_{stem}_{args.agent}_{secrets.token_hex(2)}"
    local_dir = ROOT / "runs" / "local" / run_id
    local_dir.mkdir(parents=True)
    mode = getattr(args, "mode", None) or "kit"
    sandbox = f" --sandbox {args.sandbox}" if getattr(args, "sandbox", None) else ""
    info = json.loads(ssh_python(f"qedbench.remote_side prepare --code {shlex.quote(code)} --run-id {run_id} "
                                 f"--threads {args.threads} --max-command-s {args.max_command_s} --mode {mode}"
                                 f"{sandbox}{getattr(args, 'prepare_extra', '')}"))
    builder = getattr(args, "prompt_builder", None) or build_prompt
    prompt = builder(info, args.threads, args.max_command_s, args.time_limit)
    (local_dir / "prompt.txt").write_text(prompt)
    build, parse = BACKENDS[args.agent]
    # The agent CLI starts in an empty temporary folder, so it picks up no project files or instructions.
    cwd = Path(tempfile.mkdtemp(prefix="agentdist-"))
    command = build(args, run_id, local_dir, cwd)
    (local_dir / "command.json").write_text(json.dumps(command))
    print(f"[{run_id}] {args.agent} on {code} (n={info['n']}), budget {args.time_limit / 60:.0f} min, "
          f"compute on {transport.describe()}", file=sys.stderr)

    events, stderr_lines = [], []
    t_spawn = time.monotonic()
    proc = subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            text=True, cwd=cwd, start_new_session=True)
    proc.stdin.write(prompt)
    proc.stdin.close()

    def pump_stdout():
        with open(local_dir / "events.jsonl", "w") as sink:
            for line in proc.stdout:
                now = time.monotonic()
                try:
                    event = json.loads(line)
                except json.JSONDecodeError:
                    continue
                events.append((now, event))
                sink.write(json.dumps({"t": round(now - t_spawn, 4), "event": event}) + "\n")
                sink.flush()
                if args.verbose:
                    item = event.get("item") or {}
                    print(f"  +{now - t_spawn:7.1f}s {event.get('type')} {item.get('type', '')}", file=sys.stderr)

    def pump_stderr():
        for line in proc.stderr:
            stderr_lines.append(line)

    readers = [threading.Thread(target=pump_stdout, daemon=True), threading.Thread(target=pump_stderr, daemon=True)]
    for reader in readers:
        reader.start()
    timed_out = False
    try:
        proc.wait(timeout=args.time_limit + 120)
    except subprocess.TimeoutExpired:
        timed_out = True
        os.killpg(proc.pid, signal.SIGTERM)
        try:
            proc.wait(timeout=20)
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid, signal.SIGKILL)
            proc.wait()
    t_exit = time.monotonic()
    for reader in readers:
        reader.join(timeout=10)
    (local_dir / "stderr.txt").write_text("".join(stderr_lines))
    shutil.rmtree(cwd, ignore_errors=True)

    start, end, intervals, usage, local_exec = parse(events, t_exit)
    start = start if start is not None else t_spawn
    end = end if end is not None else t_exit
    tool_local = union_length(intervals)
    bridge = []
    if (local_dir / "bridge.jsonl").exists():
        bridge = [json.loads(line) for line in (local_dir / "bridge.jsonl").read_text().splitlines() if line.strip()]
    compute = sum(call.get("remote_wall_s") or 0.0 for call in bridge)
    turn = end - start
    timing = {"wall_s": round(t_exit - t_spawn, 3), "startup_s": round(start - t_spawn, 3), "turn_s": round(turn, 3),
              "model_s": round(max(turn - tool_local, 0.0), 3), "tool_interval_s": round(tool_local, 3),
              "compute_s": round(compute, 3), "transmission_s": round(max(tool_local - compute, 0.0), 3),
              "ai_time_s": round(max(turn - tool_local, 0.0) + compute, 3), "tool_calls": len(bridge),
              "model_rounds": len(intervals) + 1, "tokens": usage}
    payload = {"timing": timing,
               "agent": {"backend": args.agent, "model": args.model, "effort": args.effort},
               "audit": {"local_exec_events": local_exec, "agent_exit": "timeout" if timed_out else proc.returncode,
                         "agent_error": agent_error(events)},
               "config": {"time_limit_s": args.time_limit, "max_command_s": args.max_command_s,
                          "protocol": getattr(args, "protocol", "bare prompt"),
                          "library_entries": info.get("library_entries"),
                          "published_given": info.get("published_given"),
                          "continued_from": info.get("continued_from")}}
    flag = " --no-record" if getattr(args, "no_record", False) else ""
    record = json.loads(ssh_python(f"qedbench.remote_side finalize --run-id {run_id}{flag}",
                                   stdin=json.dumps(payload), timeout=1800))
    (local_dir / "record.json").write_text(json.dumps(record, indent=1))
    return record
