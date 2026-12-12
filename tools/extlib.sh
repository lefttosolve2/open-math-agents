#!/usr/bin/env bash
# Install the external Lean libraries of tools/external_libs.txt where tools/check.sh looks for them:
#   $OMA_FC/.lake/packages/.oma-extlib/<Module>/lib/   the .olean files
#   $OMA_FC/.lake/packages/.oma-extlib/<Module>/COMMIT the source commit they were built from
#   $OMA_FC/.lake/packages/.oma-extlib/<Module>/PIN    "<lean toolchain> <mathlib commit>" they were built for
# Usage: tools/extlib.sh            download each archive and check its SHA-256 (seconds to minutes)
#        tools/extlib.sh --build    compile each library from its source instead (hours; trusts nothing but the
#                                   source at the pinned commit, Lean and Mathlib)
# Needs OMA_FC = the pinned formal-conjectures checkout (default .oma/formal-conjectures), lake on PATH (or under
# ELAN_HOME), curl, zstd, tar, sha256sum; --build also needs git. A library already installed at the listed commit
# is left alone. Trusted code: run it from main only, never on a pull request's files.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
FC="${OMA_FC:-$ROOT/.oma/formal-conjectures}"
MODE="${1:-download}"
case "$MODE" in download|--build) ;; *) echo "usage: tools/extlib.sh [--build]" >&2; exit 2 ;; esac
[ -d "$FC" ] || { echo "extlib: $FC is missing (run tools/oma.sh setup first)" >&2; exit 2; }
[ -z "${ELAN_HOME:-}" ] || PATH="$ELAN_HOME/bin:$PATH"
for NEED in curl tar sha256sum; do
  command -v "$NEED" >/dev/null 2>&1 || { echo "extlib: $NEED is missing" >&2; exit 2; }
done
[ "$MODE" = download ] || command -v git >/dev/null 2>&1 || { echo "extlib: git is missing" >&2; exit 2; }
[ "$MODE" = download ] || command -v lake >/dev/null 2>&1 || { echo "extlib: lake is missing (or not on PATH)" >&2; exit 2; }
command -v zstd >/dev/null 2>&1 || { echo "extlib: zstd is missing" >&2; exit 2; }
BASE="$FC/.lake/packages/.oma-extlib"
FCTC="$(tr -d '[:space:]' < "$FC/lean-toolchain")"
FCML="$(python3 -I -c 'import json,sys;print(next((p.get("rev","") for p in json.load(open(sys.argv[1])).get("packages",[]) if p.get("name")=="mathlib"),""))' "$FC/lake-manifest.json")"
mkdir -p "$BASE"
while read -r KEY MODULE REPO COMMIT URL SHA TC ML REST; do
  [ "$KEY" = library ] && [ -n "$ML" ] && [ -z "$REST" ] || continue
  printf '%s' "$MODULE" | grep -Eq '^[A-Z][A-Za-z0-9]*$' || { echo "extlib: bad module name $MODULE" >&2; exit 2; }
  printf '%s' "$COMMIT" | grep -Eq '^[0-9a-f]{40}$' || { echo "extlib: $MODULE: the commit must be a full hash" >&2; exit 2; }
  if [ "$TC" != "$FCTC" ] || [ "$ML" != "$FCML" ]; then
    echo "extlib: $MODULE: listed for Lean $TC and Mathlib $ML, but the pin is $FCTC and $FCML; not installed" >&2; exit 1
  fi
  DEST="$BASE/$MODULE"
  if [ "$(cat "$DEST/COMMIT" 2>/dev/null)" = "$COMMIT" ] && [ "$(cat "$DEST/PIN" 2>/dev/null)" = "$TC $ML" ] \
      && [ -f "$DEST/lib/$MODULE.olean" ]; then
    echo "extlib: $MODULE already installed at $COMMIT"; continue
  fi
  TMP="$(mktemp -d "$BASE/.tmp.XXXXXX")"
  trap 'chmod -R u+w "$TMP" 2>/dev/null; rm -rf "$TMP"' EXIT
  chmod 755 "$TMP"; mkdir "$TMP/lib"
  if [ "$MODE" = --build ]; then
    git init -q "$TMP/src"
    git -C "$TMP/src" remote add origin "https://github.com/$REPO"
    git -C "$TMP/src" fetch -q --depth 1 origin "$COMMIT"
    git -C "$TMP/src" checkout -q FETCH_HEAD
    [ "$(git -C "$TMP/src" rev-parse HEAD)" = "$COMMIT" ] || { echo "extlib: $MODULE: fetched another commit" >&2; exit 1; }
    cmp -s "$TMP/src/lean-toolchain" "$FC/lean-toolchain" || { echo "extlib: $MODULE: its Lean toolchain is not the pinned one" >&2; exit 1; }
    grep -q "\"$ML\"" "$TMP/src/lake-manifest.json" || { echo "extlib: $MODULE: its Mathlib is not the pinned one" >&2; exit 1; }
    (cd "$TMP/src" && lake exe cache get && lake build "$MODULE")
    (cd "$TMP/src/.lake/build/lib/lean" && find . -name '*.olean' -print0 | tar --null --no-recursion -cf - -T -) | tar -xf - -C "$TMP/lib"
  else
    printf '%s' "$SHA" | grep -Eq '^[0-9a-f]{64}$' || { echo "extlib: $MODULE: no SHA-256 listed for its archive" >&2; exit 1; }
    curl -sSfL --retry 3 -o "$TMP/archive" "$URL"
    echo "$SHA  $TMP/archive" | sha256sum -c --quiet - || { echo "extlib: $MODULE: the archive does not have the listed SHA-256" >&2; exit 1; }
    # Only regular .olean files with plain relative names are taken from the archive.
    if zstd -dc "$TMP/archive" | tar -tvf - | grep -Ev '^-[rwx-]{9} .* (\./)?([A-Za-z0-9_]+/)*[A-Za-z0-9_]+\.olean$' | grep -q .; then
      echo "extlib: $MODULE: the archive holds something other than .olean files" >&2; exit 1
    fi
    zstd -dc "$TMP/archive" | tar -xf - -C "$TMP/lib" --no-same-owner --no-same-permissions
    rm -f "$TMP/archive"
  fi
  [ -f "$TMP/lib/$MODULE.olean" ] || { echo "extlib: $MODULE: $MODULE.olean is not in the result" >&2; exit 1; }
  rm -rf "$TMP/src"
  printf '%s\n' "$COMMIT" > "$TMP/COMMIT"
  printf '%s %s\n' "$TC" "$ML" > "$TMP/PIN"
  chmod -R a-w "$TMP/lib"
  if [ -e "$DEST" ]; then chmod -R u+w "$DEST"; rm -rf "$DEST"; fi
  mv "$TMP" "$DEST"
  trap - EXIT
  echo "extlib: installed $MODULE at $COMMIT ($(find "$DEST/lib" -name '*.olean' | wc -l) modules, $(du -sh "$DEST/lib" | cut -f1))"
done < <(sed 's/#.*//' "$ROOT/tools/external_libs.txt")
