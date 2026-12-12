#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
lake --wfail build Relative
lake env lean -DwarningAsError=true scripts/CheckAxioms.lean
