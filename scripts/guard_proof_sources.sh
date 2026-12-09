#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

git check-ignore -q vendor/cm_2610_31112/anc/lean/QuadraticPi.lean
if [[ -n "$(git ls-files -- vendor/)" || -n "$(git log --all --format=%H -- vendor/)" ]]; then
  echo "Vendor files are present in Git" >&2
  exit 1
fi

if grep -rEn '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|implemented_by|unsafe|sorryAx|trustCompiler|extern)([^[:alnum:]_]|$)' \
    CmPeriodsRidout CmPeriodsRidout.lean Axioms.lean Controls.lean; then
  echo "Disallowed proof source token" >&2
  exit 1
fi
scripts/fetch_cm_source.sh --check
printf 'PASS: consuming proof sources and vendor exclusion\n'
