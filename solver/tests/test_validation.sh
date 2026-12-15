#!/usr/bin/env bash
# Run ON the compute host: checks that qedbench/validate_run.py accepts a correct certifier,
# rejects a broken one and reports a missing one; that it re-runs the claimed exclusion; and
# that controls are also run with shortcuts forbidden.   bash tests/test_validation.sh
set -euo pipefail
cd "$(dirname "$0")/.."
verdict() { .venv-ai/bin/python -m qedbench.validate_run --run-id "$1" --reference-seconds 10 --certify-timeout 60 \
              --control-timeout 60 --threads 4 | python3 -c "import sys, json; print(json.load(sys.stdin)['trust'])"; }
RID="_valtest_$$"
python3 -m qedbench.remote_side prepare --code examples/steane/steane.json --run-id "$RID" --threads 4 --mode kit > /dev/null
W="runs/ai/$RID/work"
trap 'rm -rf "runs/ai/$RID"' EXIT
printf '{"d_upper": 3, "witness_sector": "Z", "witness_support": [0,1,2], "d_lower": 3, "certified": true, "best_guess": 3, "method": "test"}\n' > "$W/answer.json"

[ "$(verdict "$RID")" = "no-certifier" ] || { echo "FAIL: missing certifier not reported"; exit 1; }

printf 'echo "{\\"status\\": \\"EXCLUDED\\"}"\n' > "$W/certify.sh"
[ "$(verdict "$RID")" = "checks-failed" ] || { echo "FAIL: broken certifier accepted"; exit 1; }

cat > "$W/certify.py" <<'PY'
# complete for tiny codes: every support up to the cutoff
import itertools, json, sys
code, sector, cutoff = json.load(open(sys.argv[1])), sys.argv[2], int(sys.argv[3])
checks = code["hx"] if sector == "Z" else code["hz"]
stabs = code["hz"] if sector == "Z" else code["hx"]
pivots = {}
for row in stabs:
    v = sum(1 << q for q in row)
    while v and v.bit_length() in pivots:
        v ^= pivots[v.bit_length()]
    if v:
        pivots[v.bit_length()] = v
def trivial(support):
    v = sum(1 << q for q in support)
    while v and v.bit_length() in pivots:
        v ^= pivots[v.bit_length()]
    return v == 0
for w in range(1, cutoff + 1):
    for support in itertools.combinations(range(code["n"]), w):
        s = set(support)
        if all(sum(q in s for q in row) % 2 == 0 for row in checks) and not trivial(support):
            print(json.dumps({"status": "WITNESS", "weight": w, "support": list(support)}))
            sys.exit(0)
print(json.dumps({"status": "EXCLUDED"}))
PY
printf 'python3 certify.py "$@"\n' > "$W/certify.sh"
[ "$(verdict "$RID")" = "verified" ] || { echo "FAIL: correct certifier not verified"; exit 1; }

# --- the claimed exclusion is re-run when the reference engine does not cover it ---
field() { .venv-ai/bin/python -m qedbench.validate_run --run-id "$RID" --reference-seconds 0 --certify-timeout 60 \
            --control-timeout 60 --claim-timeout 60 --threads 4 | python3 -c "import sys, json; d = json.load(sys.stdin); print($1)"; }
[ "$(field "d['trust'], d['claim_reproduced'], d['claim']['Z']['cutoff']")" = "self-certified True 2" ] \
  || { echo "FAIL: a correct claim was not reproduced"; exit 1; }

# a lower bound above the true distance (Steane: d = 3): the certifier itself finds a logical below it
sed -i 's/"d_lower": 3/"d_lower": 4/' "$W/answer.json"
[ "$(field "d['trust'], d['claim_reproduced']")" = "checks-failed False" ] \
  || { echo "FAIL: a false lower bound survived the claim re-run"; exit 1; }
sed -i 's/"d_lower": 4/"d_lower": 3/' "$W/answer.json"

# a certifier whose search finds nothing but whose guess shortcut answers the controls:
# it passes the default control and must fail the QD_EXHAUSTIVE=1 control
cat > "$W/certify.sh" <<'SH'
if [ "${QD_EXHAUSTIVE:-0}" != 1 ]; then python3 certify.py "$@"; else echo '{"status": "EXCLUDED"}'; fi
SH
[ "$(field "d['controls']['Z']['passed'], d['controls']['Z']['exhaustive']['passed'], d['trust']")" = "True False checks-failed" ] \
  || { echo "FAIL: a control answered only by a shortcut was accepted"; exit 1; }
echo "PASS: missing -> no-certifier, broken -> checks-failed, correct -> verified, claim re-run, exhaustive controls"
