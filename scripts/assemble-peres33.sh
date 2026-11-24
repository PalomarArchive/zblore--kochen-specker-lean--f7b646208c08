#!/usr/bin/env bash
# Regenerate KochenSpecker/Peres33.lean from KochenSpecker/Peres33.lean.in and scripts/peres33.py.
# CI runs this and fails if the committed file differs, so the Lean data is exactly what the
# script computes.
set -euo pipefail
cd "$(dirname "$0")/.."
PY=$(command -v python3 || command -v python)
"$PY" scripts/peres33.py 2>/dev/null > gen.tmp
"$PY" - <<'PY'
t = open('KochenSpecker/Peres33.lean.in', encoding='utf8').read()
g = open('gen.tmp', encoding='utf8').read().rstrip('\n')
open('KochenSpecker/Peres33.lean', 'w', encoding='utf8', newline='\n').write(t.replace('@@GENERATED@@', g))
PY
rm gen.tmp
