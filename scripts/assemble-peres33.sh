#!/usr/bin/env bash
# Regenerate KochenSpecker/Peres33.lean from KochenSpecker/Peres33.lean.in and scripts/peres33.py.
# CI runs this and fails if the committed file differs, so the Lean data is exactly what the
# script computes.
set -euo pipefail
cd "$(dirname "$0")/.."
PY=""
for candidate in python3 python; do
  if command -v "$candidate" >/dev/null 2>&1 && "$candidate" -c 'import sys' >/dev/null 2>&1; then
    PY=$candidate
    break
  fi
done
if [ -z "$PY" ]; then
  echo "error: no working Python interpreter found" >&2
  exit 1
fi
trap 'rm -f gen.tmp' EXIT
"$PY" -X utf8 scripts/peres33.py > gen.tmp
"$PY" -X utf8 - <<'PY'
t = open('KochenSpecker/Peres33.lean.in', encoding='utf8').read()
g = open('gen.tmp', encoding='utf8').read().rstrip('\n')
open('KochenSpecker/Peres33.lean', 'w', encoding='utf8', newline='\n').write(t.replace('@@GENERATED@@', g))
PY
