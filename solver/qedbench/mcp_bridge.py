#!/usr/bin/env python3
"""Stdio MCP server that gives an LLM agent hands on the compute side, and nothing else.

The agent CLI (Codex, Claude Code, ...) runs on the driver machine, but its own
shell is disabled.  The three tools below are its only way to act; each one is
executed on the compute side (this machine or an SSH host) inside the sandbox by
remote_exec.py.

Every call is logged with monotonic timestamps next to the wall/CPU time measured
on the compute side, so the harness can separate

    model thinking  |  computing  |  transit (SSH, process start-up).

Protocol: newline-delimited JSON-RPC 2.0 (the MCP stdio transport).
"""
import argparse
import json
import subprocess
import sys
import time

TOOLS = [
    {
        "name": "run",
        "description": (
            "Run a bash command on the compute server, inside your working directory. This is the ONLY "
            "place you can compute. Returns exit code, stdout, stderr and the elapsed seconds. The command "
            "blocks until it finishes; background processes are killed when it returns. Long outputs are "
            "truncated, so redirect big outputs to files."),
        "inputSchema": {
            "type": "object",
            "properties": {
                "command": {"type": "string", "description": "bash command line"},
                "timeout_s": {"type": "number", "description": "kill the command after this many seconds (default 600)"},
            },
            "required": ["command"],
        },
    },
    {
        "name": "write_file",
        "description": "Create or overwrite a text file in your working directory on the compute server.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "path": {"type": "string", "description": "path relative to the working directory"},
                "content": {"type": "string"},
            },
            "required": ["path", "content"],
        },
    },
    {
        "name": "read_file",
        "description": "Read a text file from your working directory on the compute server.",
        "inputSchema": {
            "type": "object",
            "properties": {
                "path": {"type": "string", "description": "path relative to the working directory"},
                "max_bytes": {"type": "number", "description": "default 16000"},
            },
            "required": ["path"],
        },
    },
]


class Bridge:
    def __init__(self, args):
        self.args = args
        self.seq = 0
        self.ssh = json.loads(args.exec)  # argv of one remote_exec.py call (local python, or ssh + python3)

    def remote(self, request, timeout):
        request["run_id"] = self.args.run_id
        epoch0 = time.time()
        t0 = time.monotonic()
        try:
            proc = subprocess.run(self.ssh, input=json.dumps(request), capture_output=True, text=True,
                                  timeout=timeout)
            response = json.loads(proc.stdout) if proc.stdout.strip() else {
                "exit_code": 255, "error": f"bridge failure: {proc.stderr.strip()[:2000]}", "wall_s": 0.0, "cpu_s": 0.0}
        except subprocess.TimeoutExpired:
            response = {"exit_code": 255, "error": "bridge timeout", "wall_s": 0.0, "cpu_s": 0.0}
        except json.JSONDecodeError as error:
            response = {"exit_code": 255, "error": f"bridge decode error: {error}", "wall_s": 0.0, "cpu_s": 0.0}
        t1 = time.monotonic()
        with open(self.args.log, "a") as handle:
            handle.write(json.dumps({"seq": self.seq, "op": request["op"], "t_start": t0, "t_end": t1,
                                     "epoch_start": epoch0, "epoch_end": epoch0 + (t1 - t0),
                                     "local_s": round(t1 - t0, 4), "remote_wall_s": response.get("wall_s", 0.0),
                                     "remote_cpu_s": response.get("cpu_s", 0.0),
                                     "exit_code": response.get("exit_code")}) + "\n")
        self.seq += 1
        return response

    def call(self, name, arguments):
        if name == "run":
            limit = float(arguments.get("timeout_s", 600))
            r = self.remote({"op": "run", "command": arguments["command"], "timeout_s": limit}, limit + 120)
            if "error" in r:
                return r["error"], True
            parts = [f"exit_code: {r['exit_code']}" + ("  (TIMED OUT)" if r.get("timed_out") else ""),
                     f"elapsed_s: {r['wall_s']}"]
            if r.get("stdout"):
                parts.append("--- stdout ---\n" + r["stdout"].rstrip("\n"))
            if r.get("stderr"):
                parts.append("--- stderr ---\n" + r["stderr"].rstrip("\n"))
            return "\n".join(parts), False
        if name == "write_file":
            r = self.remote({"op": "write", "path": arguments["path"], "content": arguments["content"]}, 120)
            return (r["error"], True) if "error" in r else (f"wrote {r['bytes']} bytes to {arguments['path']}", False)
        if name == "read_file":
            r = self.remote({"op": "read", "path": arguments["path"],
                             "max_bytes": int(arguments.get("max_bytes", 16000))}, 120)
            if "error" in r:
                return r["error"], True
            note = f"\n...[truncated; file has {r['total_bytes']} bytes]" if r.get("truncated") else ""
            return r["content"] + note, False
        return f"unknown tool {name}", True


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--run-id", required=True)
    parser.add_argument("--exec", required=True, help="JSON argv that runs qedbench/remote_exec.py on the compute side")
    parser.add_argument("--log", required=True)
    bridge = Bridge(parser.parse_args())

    def send(message):
        sys.stdout.write(json.dumps(message) + "\n")
        sys.stdout.flush()

    for line in sys.stdin:
        line = line.strip()
        if not line:
            continue
        try:
            message = json.loads(line)
        except json.JSONDecodeError:
            continue
        method, ident = message.get("method"), message.get("id")
        if method == "initialize":
            version = (message.get("params") or {}).get("protocolVersion", "2025-06-18")
            send({"jsonrpc": "2.0", "id": ident, "result": {
                "protocolVersion": version, "capabilities": {"tools": {}},
                "serverInfo": {"name": "compute", "version": "1.0"}}})
        elif method == "ping":
            send({"jsonrpc": "2.0", "id": ident, "result": {}})
        elif method == "tools/list":
            send({"jsonrpc": "2.0", "id": ident, "result": {"tools": TOOLS}})
        elif method == "tools/call":
            params = message.get("params") or {}
            try:
                text, failed = bridge.call(params.get("name"), params.get("arguments") or {})
            except Exception as error:
                text, failed = f"{type(error).__name__}: {error}", True
            send({"jsonrpc": "2.0", "id": ident,
                  "result": {"content": [{"type": "text", "text": text}], "isError": failed}})
        elif ident is not None:
            send({"jsonrpc": "2.0", "id": ident, "error": {"code": -32601, "message": f"unknown method {method}"}})


if __name__ == "__main__":
    main()
