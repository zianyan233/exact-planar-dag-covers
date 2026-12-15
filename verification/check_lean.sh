#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/../lean"
LOCKDIR="/tmp/math-sprint-lean-build.lock"
while ! mkdir "$LOCKDIR" 2>/dev/null; do sleep 5; done
trap 'rmdir "$LOCKDIR" 2>/dev/null || true' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
if [[ ${1:-} == --fetch ]]; then
  lake exe cache get
fi
lake build
lake env lean Audit.lean
