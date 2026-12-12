#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
tex=$(git config --local --get relative.manuscript || true)
if [ -n "$tex" ]; then
  python3 scripts/check_status.py --tex "$tex"
else
  python3 scripts/check_status.py
fi
lake --wfail build Relative
lake env lean -DwarningAsError=true scripts/CheckAxioms.lean
