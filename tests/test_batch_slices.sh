#!/usr/bin/env bash
# tools/batch_check.sh: merge refs are fetched in time slices, so a shard checks what is described so far instead of
# fetching every unrouted merge ref before its first check (run 46523447540: 32 of 45 minutes on every shard).
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
scratch=$(mktemp -d); trap '[[ -n ${KEEP:-} ]] || rm -rf "$scratch"' EXIT
export BC="$scratch/bc" WS="$scratch/ws" SHARD=3 SHARDS=64 LANES=2
mkdir -p "$BC" "$WS"
sed '/^case "$CMD" in/,$d' "$repo/tools/batch_check.sh" > "$scratch/shard.sh"
source "$scratch/shard.sh"
set +u

# ---- fetch_batch_refs: one slice per call --------------------------------------------------------------------------
# A clock the test owns: every fetch of a chunk takes 85 seconds, as measured against the repository on 30 Nov.
CLOCK=1000000
date() { echo "$CLOCK"; }
git() {
  case " $* " in
    *" fetch "*) echo "$*" >> "$scratch/fetches"; CLOCK=$(( CLOCK + 85 )) ;;
  esac
  return 0
}
oid() { printf 'f%039x' "$1"; }
: > "$BC/missing.txt"
for i in $(seq 1 1000); do printf '%s %s %s\n' "$i" "$(oid $((i + 5000)))" "$(oid "$i")" >> "$BC/missing.txt"; done
BATCH_DEADLINE=$(( CLOCK + 100000 ))

# pilot shard (3 of 64): the first call fetches one chunk and leaves the rest
: > "$scratch/fetches"; fetch_batch_refs
[[ $(wc -l < "$scratch/fetches") == 1 ]]
[[ $(cat "$BC/refs.left") == 600 ]]
# the oldest and the newest pull requests are in that first chunk, the middle ones are not
for pr in 1 200 801 1000; do grep -Eq ":refs/oma/m/$pr( |\$)" "$scratch/fetches"; done
for pr in 201 500 800; do if grep -Eq ":refs/oma/m/$pr( |\$)" "$scratch/fetches"; then echo "#$pr fetched in the first slice" >&2; exit 1; fi; done
[[ $(tr ' ' '\n' < "$scratch/fetches" | grep -c '^+') == 400 ]]

# a shard outside the pilot fetches everything in one call, as before
SHARD=4; : > "$scratch/fetches"; fetch_batch_refs
[[ $(wc -l < "$scratch/fetches") == 3 && ! -e "$BC/refs.left" ]]
# BATCH_FETCH_SLICE decides for every shard: 0 turns the slices off on a pilot shard, a value turns them on elsewhere
SHARD=3; BATCH_FETCH_SLICE=0; : > "$scratch/fetches"; fetch_batch_refs
[[ $(wc -l < "$scratch/fetches") == 3 && ! -e "$BC/refs.left" ]]
SHARD=4; BATCH_FETCH_SLICE=200; : > "$scratch/fetches"; fetch_batch_refs
[[ $(wc -l < "$scratch/fetches") == 3 && ! -e "$BC/refs.left" ]]   # 85 + 85 < 200: the third chunk still starts
BATCH_FETCH_SLICE=100; : > "$scratch/fetches"; fetch_batch_refs
[[ $(wc -l < "$scratch/fetches") == 2 && $(cat "$BC/refs.left") == 200 ]]
unset BATCH_FETCH_SLICE; SHARD=3
# a short list is one fetch and leaves nothing
head -n 300 "$BC/missing.txt" > "$BC/m300"; cp "$BC/missing.txt" "$BC/all"; cp "$BC/m300" "$BC/missing.txt"
: > "$scratch/fetches"; fetch_batch_refs
[[ $(wc -l < "$scratch/fetches") == 1 && ! -e "$BC/refs.left" ]]
cp "$BC/all" "$BC/missing.txt"
# the deadline still wins, and a remainder from an earlier call does not outlive it
echo 600 > "$BC/refs.left"; BATCH_DEADLINE=$(( CLOCK - 1 )); : > "$scratch/fetches"
fetch_batch_refs > "$scratch/log"
[[ ! -s "$scratch/fetches" && ! -e "$BC/refs.left" ]]; grep -q "deadline reached, 1000 merge refs left unfetched" "$scratch/log"
# describe() with nothing new to describe clears a stale remainder (the worker would otherwise spin on it)
BATCH_DEADLINE=$(( CLOCK + 100000 )); echo 600 > "$BC/refs.left"
: > "$BC/open.txt"; : > "$BC/rej.tsv"; : > "$BC/meta.tsv"; rm -f "$BC/reviewed.tsv" "$BC/other_routes.tsv"
describe
[[ ! -e "$BC/refs.left" ]]
unset -f date git

# ---- the worker loop: checks start after the first slice and the remaining slices use the time the lanes are busy ---
# Six pull requests to check; the merge refs come in three slices of two. describe() is the stub: each call "fetches"
# the next two and leaves a remainder until the third call.
export GITHUB_RUN_ID=1 GITHUB_RUN_ATTEMPT=1 CHECK_MEM=6G
rm -rf "$BC"; mkdir -p "$BC" "$WS/.github"
echo "1 h m" > "$BC/open.txt"
git() {
  case "$3" in
    ls-remote) echo x >> "$BC/listings"; printf '%s\trefs/pull/1/head\n%s\trefs/pull/1/merge\n' "$(printf 'a%039d' 1)" "$(printf 'b%039d' 1)" ;;
    fetch|checkout) return 0 ;;
    *) return 1 ;;
  esac
}
sleep() { command sleep 0.02; }
read_extra_lane() { :; }
SLICES=0
describe() {
  rm -f "$BC/refs.left"
  SLICES=$(( SLICES + 1 )); echo "$SLICES $(busy)" >> "$BC/slices"
  if (( SLICES < 3 )); then echo 2 > "$BC/refs.left"; fi
  echo "$(( SLICES * 2 ))" > "$BC/described"
  command sleep 0.2   # a slice takes time: the lanes work meanwhile
}
pick() {  # hands out pull request n + 1 once the slices so far have described it
  local have; have=$(cat "$BC/described" 2>/dev/null || echo 0)
  if (( $1 < have && $1 < 6 )); then printf '%d head%d merge%d\n' "$(( $1 + 1 ))" "$1" "$1"; fi
}
prepare() { mkdir -p "$1"; echo "$2" > "$1/pr"; return 1; }
sandbox() { echo "$(cat "$1/pr") $(cat "$BC/described")" >> "$BC/started"; command sleep 0.3; printf '{"verdict":"accepted"}\n' > "$1/verdict.json"; }
record() { echo "$2" >> "$BC/recorded"; if [[ $(wc -l < "$BC/recorded") -eq 6 ]]; then touch "$BC/stop"; fi; }
contended() { return 1; }
BATCH_DEADLINE=$(( $(command date -u +%s) + 30 ))
worker > "$scratch/worker.log" 2>&1
# every pull request was checked once
sort -n "$BC/recorded" | cmp - <(seq 1 6)
# the first checks started when only the first slice was in (2 of 6 described), not after the whole backlog
[[ $(sort -n "$BC/started" | head -1 | awk '{print $2}') == 2 ]]
# the second and third slices ran while both lanes were busy
[[ $(awk '$1 > 1 && $2 == 2' "$BC/slices" | wc -l) -ge 1 ]]
# one listing for the first slice; the slices that followed reused it (the lanes were fed, the listing was fresh)
[[ $(wc -l < "$BC/listings") -le 3 ]]

# ---- a census gap (degraded mode): an empty pick does not end the worker while merge refs are still to fetch ----------
rm -rf "$BC"; mkdir -p "$BC/census"; echo "1 h m" > "$BC/open.txt"
export BATCH_CENSUS="$BC/census"; touch "$BC/census/rejection-gaps.tsv"; unset GH_TOKEN
SLICES=0
describe() {  # the first two slices describe nothing that belongs to this shard, the third describes one pull request
  rm -f "$BC/refs.left"
  SLICES=$(( SLICES + 1 ))
  if (( SLICES < 3 )); then echo 2 > "$BC/refs.left"; else echo 1 > "$BC/described"; fi
}
pick() { if [[ -e "$BC/described" && $1 == 0 ]]; then echo "7 head merge"; fi; }
record() { echo "$2" >> "$BC/recorded"; }
BATCH_DEADLINE=$(( $(command date -u +%s) + 30 ))
worker > "$scratch/worker2.log" 2>&1
[[ $(cat "$BC/recorded") == 7 ]] || { cat "$scratch/worker2.log"; exit 1; }
(( SLICES >= 3 ))
echo "batch slices: the first check starts after one slice, the rest of the merge refs are fetched while the lanes work: passed."
