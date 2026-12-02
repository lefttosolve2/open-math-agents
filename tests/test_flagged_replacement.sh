#!/usr/bin/env bash
# tools/flagged_hold.sh misstated_replacement: a flagged id with a proof already on main is a reopened problem
# (its replacement is a fresh solve, exempt from the shortest-proof rule); a flagged id with no proof on main
# is not (its proofs stay held); an unflagged id with a proof is not. Read from a real git HEAD, like the merger.
set -eu -o pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
source "$root/tools/flagged_hold.sh"
mkdir -p "$tmp/base/content" "$tmp/base/proofs"
git -C "$tmp/base" init -q -b main
printf '{"flagged": {"mo-1": {"reason": "vacuous"}}}\n' > "$tmp/base/content/open_review.json"
printf '{"flagged": {}}\n' > "$tmp/base/content/community_review.json"
git -C "$tmp/base" add -A; git -C "$tmp/base" -c user.email=t@e -c user.name=t commit -qm review
# flagged, no proof on main yet: held, not a replacement
if flagged_hold mo-1 "$tmp/base" >/dev/null; then echo "ok: flagged with no proof is held"; else echo "FAIL: flagged with no proof should be held"; exit 1; fi
if misstated_replacement mo-1 "$tmp/base" >/dev/null; then echo "FAIL: flagged with no proof must not count as a replacement"; exit 1; else echo "ok: flagged with no proof is not a replacement"; fi
# flagged, proof on main: a replacement, and no longer held
echo proof > "$tmp/base/proofs/mo-1.lean"
git -C "$tmp/base" add -A; git -C "$tmp/base" -c user.email=t@e -c user.name=t commit -qm proof
if flagged_hold mo-1 "$tmp/base" >/dev/null; then echo "FAIL: flagged with a proof on main should not be held"; exit 1; else echo "ok: flagged with a proof on main is not held"; fi
if misstated_replacement mo-1 "$tmp/base" >/dev/null; then echo "ok: flagged with a proof on main is a replacement"; else echo "FAIL: flagged with a proof on main should be a replacement"; exit 1; fi
# unflagged, proof on main: not a replacement
echo proof > "$tmp/base/proofs/mo-2.lean"
git -C "$tmp/base" add -A; git -C "$tmp/base" -c user.email=t@e -c user.name=t commit -qm proof2
if misstated_replacement mo-2 "$tmp/base" >/dev/null; then echo "FAIL: unflagged proof must not count as a replacement"; exit 1; else echo "ok: unflagged proof is not a replacement"; fi
# a bad id is never a replacement
if misstated_replacement '../mo-1' "$tmp/base" >/dev/null; then echo "FAIL: bad id"; exit 1; else echo "ok: bad id refused"; fi
echo 'Verified misstated_replacement: flagged+proof only.'
