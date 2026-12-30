#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"

if [[ $# -gt 1 || ( $# -eq 1 && "$1" != "--inadvisably-no-sandbox" ) ]]; then
  echo 'Usage: scripts/verify.sh [--inadvisably-no-sandbox]' >&2
  exit 2
fi
if [[ $# -eq 1 ]]; then
  echo 'Local diagnostic only. Comparator will run without its sandbox.' >&2
fi

logs=.lake/verification
mkdir -p "$logs"
lean --version
lake build Challenge Solution 2>&1 | tee "$logs/build.txt"
lake env lean scripts/Audit.lean 2>&1 | tee "$logs/axioms.txt"
python3 scripts/check.py "$logs/axioms.txt"
lake comparator --paranoid "$@" 2>&1 | tee "$logs/comparator.txt"
python3 scripts/check.py "$logs/axioms.txt" "$logs/comparator.txt"
