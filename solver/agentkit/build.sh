#!/usr/bin/env bash
# Run ON the compute host after `make -C aitools`: assemble the utility kit from the
# analysis half of the toolbox.  The solver binaries and sources are NOT copied.
set -euo pipefail
cd "$(dirname "$0")"
rm -rf lib bin
mkdir -p lib/qdtools lib/bin bin
cp ../aitools/qdtools/__init__.py ../aitools/qdtools/gf2.py ../aitools/qdtools/css.py ../aitools/qdtools/core.py lib/qdtools/
cp ../aitools/bin/qd_lin lib/bin/qd_lin
cp kit.sh bin/kit && chmod +x bin/kit
if ls lib/qdtools | grep -q -E "^cli\.py$" || [ -e lib/bin/qd_exact ] || [ -e lib/bin/qd_isd ]; then
  echo "ERROR: a solver leaked into the kit" >&2; exit 1
fi
echo "kit assembled: $(ls lib/qdtools | tr '\n' ' ') + qd_lin"
