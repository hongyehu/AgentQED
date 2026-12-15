#!/usr/bin/env python3
"""A scripted stand-in for a language-model agent, used to check an installation end to end.

It talks MCP to qedbench/mcp_bridge.py exactly as Codex or Claude Code would (so the sandbox, the
bridge, the time accounting, the witness verification, the post-run checks and the memory update
are all exercised), solves a tiny code (n <= 30) by brute force, and delivers what the playbook
asks for: answer.json, structure.md, certify.sh, memory/NOTE.md and memory/tools/.

It prints Codex-style JSON events on stdout so that the harness's time accounting runs unchanged.
No model is called and nothing leaves the machine.

    python3 -m agentdist solve examples/steane/steane.json --agent selftest      (or: python3 -m agentdist selftest)
"""
import argparse
import json
import subprocess
import sys

BRUTE_FORCE = r'''#!/usr/bin/env python3
"""Exhaustive search over all supports up to a cutoff (tiny codes only).

    python3 bf.py solve   code.json                 -> writes answer.json (exact distance of both sectors)
    python3 bf.py certify code.json <X|Z> <cutoff>  -> last line {"status": "EXCLUDED"} or {"status": "WITNESS", ...}
"""
import itertools, json, sys


def sector_data(code, sector):
    checks = code["hx"] if sector == "Z" else code["hz"]   # Z-type logicals: zero syndrome on hx
    stabs = code["hz"] if sector == "Z" else code["hx"]    # ... and not in the row space of hz
    columns = [0] * code["n"]
    for index, row in enumerate(checks):
        for q in row:
            columns[q] ^= 1 << index
    pivots = {}
    for row in stabs:
        v = 0
        for q in row:
            v ^= 1 << q
        while v and v.bit_length() in pivots:
            v ^= pivots[v.bit_length()]
        if v:
            pivots[v.bit_length()] = v
    return columns, pivots


def lightest(code, sector, cutoff):
    """The lightest nontrivial logical of weight <= cutoff in this sector, or None (complete search)."""
    columns, pivots = sector_data(code, sector)
    for weight in range(1, cutoff + 1):
        for support in itertools.combinations(range(code["n"]), weight):
            syndrome = 0
            for q in support:
                syndrome ^= columns[q]
            if syndrome:
                continue
            v = 0
            for q in support:
                v ^= 1 << q
            while v and v.bit_length() in pivots:
                v ^= pivots[v.bit_length()]
            if v:
                return list(support)
    return None


def main():
    mode, code = sys.argv[1], json.load(open(sys.argv[2]))
    if code["n"] > 30:
        raise SystemExit("bf.py is for tiny codes only (n <= 30)")
    if mode == "certify":
        support = lightest(code, sys.argv[3], int(sys.argv[4]))
        print(json.dumps({"status": "EXCLUDED"} if support is None else
                         {"status": "WITNESS", "weight": len(support), "support": support}))
        return
    found = {s: lightest(code, s, code["n"]) for s in ("X", "Z")}
    found = {s: v for s, v in found.items() if v is not None}
    sector = min(found, key=lambda s: len(found[s]))
    d = len(found[sector])
    answer = {"d_upper": d, "witness_sector": sector, "witness_support": found[sector], "d_lower": d,
              "certified": True, "best_guess": d,
              "method": "Complete enumeration of all supports in both sectors (tiny code); the lightest nontrivial "
                        "logical operator found is the witness, and the exhaustive search below its weight is the "
                        "lower bound."}
    json.dump(answer, open("answer.json", "w"), indent=1)
    print(json.dumps({"d_X": len(found.get("X", [])) or None, "d_Z": len(found.get("Z", [])) or None, "d": d}))


if __name__ == "__main__":
    main()
'''

CERTIFY = '''#!/usr/bin/env bash
# bash certify.sh <code.json> <X|Z> <cutoff>: complete search through the cutoff (tiny codes only)
HERE="$(cd "$(dirname "$0")" && pwd)"
exec python3 "$HERE/bf.py" certify "$1" "$2" "$3"
'''

NOTE = """# Tiny codes, solved by complete enumeration (installation self-test)

## Recognise it by
- n <= 30 qubits, any check weights. Nothing else is assumed about the structure.

## What worked
- Enumerate all supports by increasing weight in each sector; a support is a logical if its syndrome vanishes
  (XOR of per-qubit check masks) and it does not reduce to zero against an echelon basis of the stabilizers.
- The first nontrivial logical found is the minimum, so the search below it is the lower bound.

## Measured
- Not applicable: this entry comes from the scripted self-test, not from a language-model run.

## What did not work
- Nothing tried.

## How to run the tools
- `python3 bf.py solve code.json` writes answer.json; `bash certify.sh code.json Z 2` prints the verdict line.

## Limits
- Exponential in n: refuses codes with n > 30.
"""


class Agent:
    def __init__(self, bridge_argv):
        self.proc = subprocess.Popen(bridge_argv, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        self.next_id = 0
        self.items = 0

    def emit(self, event):
        sys.stdout.write(json.dumps(event) + "\n")
        sys.stdout.flush()

    def request(self, method, params=None):
        self.next_id += 1
        self.proc.stdin.write(json.dumps({"jsonrpc": "2.0", "id": self.next_id, "method": method,
                                          "params": params or {}}) + "\n")
        self.proc.stdin.flush()
        while True:
            line = self.proc.stdout.readline()
            if not line:
                raise RuntimeError("the MCP bridge closed its output")
            message = json.loads(line)
            if message.get("id") == self.next_id:
                if "error" in message:
                    raise RuntimeError(f"MCP error: {message['error']}")
                return message["result"]

    def tool(self, name, **arguments):
        self.items += 1
        item = {"id": f"item_{self.items}", "type": "mcp_tool_call", "server": "compute", "tool": name}
        self.emit({"type": "item.started", "item": item})
        result = self.request("tools/call", {"name": name, "arguments": arguments})
        self.emit({"type": "item.completed", "item": item})
        text = "".join(part.get("text", "") for part in result.get("content", []))
        if result.get("isError"):
            raise RuntimeError(f"tool {name} failed: {text[:2000]}")
        return text

    def run(self, command, timeout_s=600):
        text = self.tool("run", command=command, timeout_s=timeout_s)
        if not text.startswith("exit_code: 0"):
            raise RuntimeError(f"command failed: {command}\n{text[:2000]}")
        return text

    def message(self, text):
        self.items += 1
        self.emit({"type": "item.completed", "item": {"id": f"item_{self.items}", "type": "agent_message", "text": text}})


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--bridge", required=True, help="JSON argv of the MCP bridge")
    args = parser.parse_args()
    sys.stdin.read()  # the playbook: a scripted agent does not need it
    agent = Agent(json.loads(args.bridge))
    agent.emit({"type": "thread.started"})
    agent.emit({"type": "turn.started"})
    try:
        agent.request("initialize", {"protocolVersion": "2025-06-18", "capabilities": {},
                                     "clientInfo": {"name": "agentdist-selftest", "version": "1.0"}})
        tools = {tool["name"] for tool in agent.request("tools/list")["tools"]}
        if tools != {"run", "write_file", "read_file"}:
            raise RuntimeError(f"unexpected tool set {sorted(tools)}")
        info = agent.run("kit info code.json")
        agent.tool("write_file", path="bf.py", content=BRUTE_FORCE)
        agent.tool("write_file", path="certify.sh", content=CERTIFY)
        found = agent.run("python3 bf.py solve code.json")
        answer = json.loads(agent.tool("read_file", path="answer.json"))
        support = ",".join(str(q) for q in answer["witness_support"])
        agent.run(f"kit verify code.json --sector {answer['witness_sector']} --support {support}")
        agent.run(f"bash certify.sh code.json {answer['witness_sector']} {answer['d_upper'] - 1}")
        agent.tool("write_file", path="structure.md",
                   content="# Structure\n\nTiny code; no structure was used. Output of `kit info`:\n\n```\n"
                           + info.split("--- stdout ---", 1)[-1].strip()[:3000] + "\n```\n")
        agent.tool("write_file", path="memory/NOTE.md", content=NOTE)
        agent.tool("write_file", path="memory/tools/bf.py", content=BRUTE_FORCE)
        agent.tool("write_file", path="memory/tools/certify.sh", content=CERTIFY)
        agent.message(f"Self-test finished: d = {answer['d_upper']} by complete enumeration. "
                      + found.split("--- stdout ---", 1)[-1].strip())
        agent.emit({"type": "turn.completed", "usage": {"input_tokens": 0, "output_tokens": 0}})
    except Exception as error:
        agent.emit({"type": "turn.failed", "error": {"message": f"{type(error).__name__}: {error}"}})
        return 1
    finally:
        agent.proc.stdin.close()
        agent.proc.wait(timeout=30)
    return 0


if __name__ == "__main__":
    sys.exit(main())
