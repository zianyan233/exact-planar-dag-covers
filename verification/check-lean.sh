#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/../lean"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
log="$work/axioms.log"
lake env bash -s -- "$work" <<'LEAN_BUILD' | tee "$log"
set -euo pipefail
export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
lean -j1 -DwarningAsError=true -o "$1/InheritedPorts.olean" InheritedPorts.lean
lean -j1 -DwarningAsError=true -o "$1/PortBudget.olean" PortBudget.lean
lean -j1 -DwarningAsError=true Probe.lean
LEAN_BUILD
python3 - "$log" <<'PY'
import re
import sys
from pathlib import Path
want = set(re.findall(r"^#print axioms (\S+)$", Path("Probe.lean").read_text(), re.M))
raw = Path(sys.argv[1]).read_text()
seen = {k: {a.strip() for a in v.split(",") if a.strip()}
        for k, v in re.findall(r"^'(.*?)' depends on axioms: \[([^\]]*)\]$", raw, re.M)}
seen.update((k, set()) for k in re.findall(r"^'(.*?)' does not depend on any axioms$", raw, re.M))
assert len(want) == 38 and set(seen) == want
assert all(v <= {"propext", "Classical.choice", "Quot.sound"} for v in seen.values())
print(f"PASS: {len(want)} declarations; standard axioms only")
PY
