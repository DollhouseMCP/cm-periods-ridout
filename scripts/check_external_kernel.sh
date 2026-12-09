#!/usr/bin/env bash
set -euo pipefail

if [[ $# -ne 3 ]]; then
  echo "Usage: $0 LEAN4EXPORT_CHECKOUT NANODA_CHECKOUT AUDIT_DIR" >&2
  exit 2
fi

exporter_dir=$(cd "$1" && pwd)
checker_dir=$(cd "$2" && pwd)
mkdir -p "$3"
audit_dir=$(cd "$3" && pwd)
cd "$(dirname "$0")/.."

exporter_revision=$(git -C "$exporter_dir" rev-parse HEAD)
checker_revision=$(git -C "$checker_dir" rev-parse HEAD)
test "$exporter_revision" = 076e8e57707e813375e8f9da8bf989799ace9680
test "$checker_revision" = 7aa17cf6d5aca6a298db935f5a317076db2d1e25
printf 'lean4export %s\nNanoda %s\n' "$exporter_revision" "$checker_revision"

run=()
if [[ "$(uname -s)" == Darwin ]]; then
  run=(taskpolicy -b)
fi

endpoints=()
while IFS= read -r endpoint; do
  endpoints+=("$endpoint")
done < <(sed -nE 's/^#check (CmPeriodsRidout\.[[:alnum:]_]+)$/\1/p' Axioms.lean)
test "${#endpoints[@]}" -gt 0
printf 'Exported endpoint %s\n' "${endpoints[@]}"
export_file="$audit_dir/cm-periods.ndjson"
"${run[@]}" lake env "$exporter_dir/.lake/build/bin/lean4export" CmPeriodsRidout \
  -- "${endpoints[@]}" > "$export_file"
printf 'Exporter exit 0\n'

python3 - "$export_file" "$audit_dir/nanoda.json" <<'PYTHON'
import hashlib
import json
from pathlib import Path
import sys

export_path = Path(sys.argv[1])
with export_path.open("rb") as data:
    digest = hashlib.sha256()
    for block in iter(lambda: data.read(1 << 20), b""):
        digest.update(block)
    print("Export SHA-256", digest.hexdigest(), flush=True)
Path(sys.argv[2]).write_text(json.dumps({
    "export_file_path": str(export_path),
    "num_threads": 2,
    "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "unpermitted_axiom_hard_error": True,
    "nat_extension": True,
    "string_extension": True,
    "print_success_message": True,
    "print_axioms": False,
}))
PYTHON

"${run[@]}" "$checker_dir/target/release/nanoda_bin" "$audit_dir/nanoda.json" | tee "$audit_dir/nanoda.log"
grep -Eq '^Checked [1-9][0-9]* declarations with no errors$' "$audit_dir/nanoda.log"
printf 'Nanoda exit 0\n'
