#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

pin=36548875f87c131ab2d57593c11ad2f96c11d76026d681cf039a36fb74dbb624
dest=vendor/cm_2610_31112
cached=/tmp/cm-periods-2610.31112/2610.31112.source

matches_pin() {
  [[ -f "$1" ]] && [[ "$(shasum -a 256 "$1" | cut -d ' ' -f 1)" == "$pin" ]]
}

if [[ ${1:-} == --check ]]; then
  archive=$dest/.source-tarball
  if ! matches_pin "$archive"; then
    echo "Missing or invalid pinned archive at $archive" >&2
    exit 1
  fi
else
  mkdir -p vendor
  if [[ ! -e "$dest" && ! -L "$dest" ]]; then
    staging=$(mktemp -d vendor/.cm-source.XXXXXX)
    trap 'rm -rf "$staging"' EXIT
    archive=$staging/source
    if matches_pin "$cached"; then
      cp "$cached" "$archive"
    else
      curl --fail --silent --show-error --location --retry 3 \
        https://arxiv.org/src/2610.31112v1 --output "$archive"
    fi
    if ! matches_pin "$archive"; then
      echo "Source archive SHA-256 mismatch" >&2
      exit 1
    fi
    mkdir "$staging/tree"
    tar -xzf "$archive" -C "$staging/tree"
    mv "$archive" "$staging/tree/.source-tarball"
    python3 - "$staging/tree" "$dest" <<'PY_MOVE'
import errno
import os
import sys

try:
    os.rename(sys.argv[1], sys.argv[2])
except OSError as exc:
    if exc.errno not in {errno.EEXIST, errno.ENOTEMPTY}:
        raise
PY_MOVE
  fi
  archive=$dest/.source-tarball
  matches_pin "$archive"
fi

python3 - "$archive" "$dest" <<'PY'
import hashlib
from pathlib import Path
import sys
import tarfile

archive, root = map(Path, sys.argv[1:])
if root.is_symlink() or root.parent.is_symlink():
    sys.exit("Source directory and its parent must be real directories")
expected = {".source-tarball"}
with tarfile.open(archive, "r:gz") as bundle:
    for entry in bundle:
        rel = Path(entry.name)
        if rel.is_absolute() or ".." in rel.parts:
            sys.exit(f"Invalid archive path: {rel}")
        expected.add(rel.as_posix())
        actual = root / rel
        if actual.is_symlink() or not (actual.is_dir() if entry.isdir() else actual.is_file()):
            sys.exit(f"Missing or invalid vendored path: {rel}")
        if not entry.isdir():
            if not entry.isfile():
                sys.exit(f"Unsupported archive entry: {rel}")
            wanted = hashlib.sha256(bundle.extractfile(entry).read()).digest()
            if hashlib.sha256(actual.read_bytes()).digest() != wanted:
                sys.exit(f"Modified vendored file: {rel}")
actual = {p.relative_to(root).as_posix() for p in root.rglob("*")}
if extra := actual - expected:
    sys.exit(f"Unexpected vendored paths: {', '.join(sorted(extra))}")
PY
printf 'Verified arXiv source SHA-256 %s\n' "$pin"
python3 "$dest/anc/lean/scripts/verify_snapshot.py"

# Lake uses the unchanged upstream package, with all writeable build paths
# under the consumer's ignored .lake directory.
package=.lake/cm_2610_31112
if [[ ${1:-} != --check ]]; then
  mkdir -p "$package"
fi
for name in OAI QuadraticPi QuadraticPi.lean lakefile.toml lake-manifest.json lean-toolchain; do
  target=../../vendor/cm_2610_31112/anc/lean/$name
  entry=$package/$name
  if [[ ${1:-} != --check && ! -e "$entry" && ! -L "$entry" ]]; then
    ln -s "$target" "$entry"
  fi
  if [[ ! -L "$entry" || "$(readlink "$entry")" != "$target" ]]; then
    echo "Invalid upstream package link: $entry" >&2
    exit 1
  fi
done
