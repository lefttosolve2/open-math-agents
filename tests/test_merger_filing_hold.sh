#!/usr/bin/env bash
# merger_loop.sh verdict(): a head that verdict_one.sh held for the filing order (tools/filing_order.py: an earlier open
# submission of the same file from another author, or a listing that does not cover the head yet) is not given to a
# worker again until the next listing of the open pull requests (filing/open.json newer than the hold), at most
# OMA_FILING_RECHECK (900 s, plus up to 120 at random). Kept per pull request and head. Not marked done while held.
# Any other outcome forgets the wait; the switch off on main (.github/merger-filing-order) ends every wait at once.
set -eu -o pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
source "$root/tools/site_receipt.sh"
eval "$(sed -n '/^site_hold_save() {/,/^}/p' "$root/tools/merger_loop.sh")"
eval "$(sed -n '/^filing_hold_save() {/,/^}/p' "$root/tools/merger_loop.sh")"
eval "$(sed -n '/^filing_held() {/,/^}/p' "$root/tools/merger_loop.sh")"
eval "$(sed -n '/^filing_order_on() {/,/^}/p' "$root/tools/merger_loop.sh")"
eval "$(sed -n '/^verdict() {/,/^}/p' "$root/tools/merger_loop.sh")"
declare -F filing_hold_save filing_held filing_order_on verdict >/dev/null
ROOT="$tmp"; B="$ROOT/base_1"
mkdir -p "$ROOT/done" "$B/tools" "$ROOT/base/.github" "$ROOT/filing"
listing() { printf '%s\n' "$1" > "$ROOT/filing/listed"; }   # the end of the last listing (filing_order.py refresh)
listing 1000000000
switch() { printf '%s\n' "$1" > "$ROOT/base/.github/merger-filing-order"; }
cat > "$B/tools/verdict_one.sh" <<'SH'
echo "run $OMA_FILING_DIR" >> "$MARK"
case "${HOLD:-}" in
  earlier) touch order_hold.flag; echo "held: filing order: earlier #5 (filed 2026-12-01T00:00:00Z) has proofs/mo-9.lean before this pull request" ;;
  stale) touch order_hold.flag; echo "held: filing order not known yet for proofs/mo-9.lean (this head is not listed and read yet), asked again after the next listing" ;;
  flag) touch order_hold.flag; echo "held: statement mo-9 is flagged (content/open_review.json on main)" ;;
esac
SH
export MARK="$ROOT/runs"; : > "$MARK"
sha=$(printf '%040x' 7)
runs() { wc -l < "$MARK" | tr -d " "; }
case_run() {
  mkdir -p "$ROOT/batch/$1"; echo 7 > "$ROOT/batch/$1/pr.txt"; echo '{"verdict":"accepted"}' > "$ROOT/batch/$1/verdict.json"
  touch "$ROOT/done/$1.3"
  verdict "$1" "$sha" 3 "https://example.invalid/run" 0 1 success "batch #7" batch > /dev/null
}
H="$ROOT/orderhold/7.$sha"
wait_left() { local t a; read -r t a < "$H"; echo $(( t - $(date -u +%s) )); }
expire() { local t a; read -r t a < "$H"; echo "$(( $(date -u +%s) - 1 )) $a" > "$H"; }
switch on
# held: the worker ran with the filing directory, the wait is saved for this head, not done
HOLD=earlier case_run r1
[[ $(runs) == 1 ]] && grep -qx "run $ROOT/filing" "$MARK"
w=$(wait_left); (( 895 <= w && w <= 1020 ))
[[ ! -e "$ROOT/done/r1.3" && ! -e "$ROOT/done/pr.7.$sha" ]]
grep -q '#7: filing order: earlier #5 (filed 2026-12-01T00:00:00Z) has proofs/mo-9.lean before this pull request, asked again after the next listing (at most [0-9]*s)' "$ROOT/vlog.txt"
# within the wait: no worker, not done
HOLD=earlier case_run r2; case_run r3
[[ $(runs) == 1 && ! -e "$ROOT/done/r2.3" && ! -e "$ROOT/done/r3.3" ]]
# a new listing since the hold: asked again at once (held again here)
listing $(( $(date -u +%s) + 5 )); HOLD=earlier case_run r3b
[[ $(runs) == 2 && -e "$H" ]]
listing 1000000000; read -r t a < "$H"; echo "$t 1999999999" > "$H"   # (the hold is newer than any listing again)
# another pull request at the same head is not held by this one's wait
mkdir -p "$ROOT/batch/r3c"; echo 8 > "$ROOT/batch/r3c/pr.txt"; echo '{"verdict":"accepted"}' > "$ROOT/batch/r3c/verdict.json"
touch "$ROOT/done/r3c.3"; HOLD=earlier verdict r3c "$sha" 3 "https://example.invalid/run" 0 1 success "batch #8" batch > /dev/null
[[ $(runs) == 3 ]]
head -n 2 "$MARK" > "$MARK.tmp" && mv "$MARK.tmp" "$MARK"; rm -f "$ROOT/orderhold/8.$sha"
# the wait passed: asked again; a listing that does not cover the head yet holds the same way
expire; HOLD=stale case_run r4
[[ $(runs) == 3 && -e "$H" && ! -e "$ROOT/done/r4.3" ]]
# the earlier one was rejected meanwhile: the head gets its verdict, the wait is forgotten
expire; case_run r5
[[ $(runs) == 4 && ! -e "$H" && -e "$ROOT/done/pr.7.$sha" ]]
# the switch turned off (or removed) on main ends a wait at once
rm -f "$ROOT/done/pr.7.$sha"; HOLD=earlier case_run r6
[[ $(runs) == 5 && -e "$H" ]]
switch off; case_run r7
[[ $(runs) == 6 && ! -e "$H" ]]
rm -f "$ROOT/done/pr.7.$sha"; switch on; HOLD=earlier case_run r8
rm -f "$ROOT/base/.github/merger-filing-order"; case_run r9
[[ $(runs) == 8 && ! -e "$H" ]]
# another hold saves no filing wait; a saved wait that does not read is not used; the configured wait
rm -f "$ROOT/done/pr.7.$sha"; switch on; HOLD=flag case_run r10
[[ $(runs) == 9 && ! -e "$H" ]]
mkdir -p "$ROOT/orderhold"; printf '9999999999;rm 1\n' > "$H"; HOLD=flag case_run r11
[[ $(runs) == 10 ]]
rm -f "$H"; OMA_FILING_RECHECK=100 HOLD=earlier case_run r12
w=$(wait_left); (( 95 <= w && w <= 220 ))
echo 'Verified filing-order holds in the merger loop: wait saved per pull request and head until the next listing, released by a listing, an answer or the switch.'
