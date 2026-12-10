#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

test -d CmPeriodsRidout
for source in CmPeriodsRidout.lean Axioms.lean Controls.lean; do
  test -f "$source"
done

git check-ignore -q vendor/cm_2610_31112/anc/lean/QuadraticPi.lean
git check-ignore -q .lake/cm_2610_31112/QuadraticPi.lean
if [[ -n "$(git ls-files -- vendor/ .lake/)" || -n "$(git log --all --format=%H -- vendor/ .lake/)" ]]; then
  echo "Fetched sources or local build files are present in Git" >&2
  exit 1
fi

if grep -rEn '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|implemented_by|unsafe|sorryAx|trustCompiler|extern|partial|opaque|debug\.skipKernelTC)([^[:alnum:]_]|$)' \
    CmPeriodsRidout CmPeriodsRidout.lean Axioms.lean Controls.lean; then
  echo "Disallowed proof source token" >&2
  exit 1
fi
scripts/fetch_cm_source.sh --check
printf 'PASS: consuming proof sources and vendor exclusion\n'
