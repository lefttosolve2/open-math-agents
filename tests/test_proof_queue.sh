#!/usr/bin/env bash
# Real Git PR refs, a coordinator checkpoint, and a separate worker checkout.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
dir=$(mktemp -d); trap 'rm -rf "$dir"' EXIT
export GIT_AUTHOR_NAME=test GIT_COMMITTER_NAME=test GIT_AUTHOR_EMAIL=t@example.com GIT_COMMITTER_EMAIL=t@example.com
export BC="$dir/discovery" WS="$dir/index" SHARD=0 SHARDS=1 MERGER_DONE="$dir/done"
mkdir -p "$MERGER_DONE"
git init -qb main "$dir/base"
g() { git -C "$dir/base" "$@"; }
mkdir -p "$dir/base/tools" "$dir/base/proofs"
cp "$repo/tools/batch_routes.py" "$dir/base/tools/"
g add tools; g commit -qm base; base=$(g rev-parse HEAD)
g checkout -qb submit
echo 'sample' > "$dir/base/proofs/sample.lean"
g add proofs; g commit -qm submitted; head=$(g rev-parse HEAD)
merge=$(g commit-tree "HEAD^{tree}" -p "$base" -p "$head" -m merge)
g update-ref refs/pull/12/head "$head"; g update-ref refs/pull/12/merge "$merge"
git clone -q --bare --branch main "$dir/base" "$WS"
snapshot="$dir/proof-queue.tsv"
bash "$repo/tools/batch_check.sh" queue "$snapshot"
grep -Fq $'1\tproofs/sample.lean\t1' "$snapshot"
(
  cd "$dir"
  printf '{}\n' > st_verdict.json; printf '{}\n' > st_rejected.json
  jq -cn --arg head "$head" '{number:12,head:$head,created_at:"2020-01-01T00:00:00Z",queueLabel:false}' > pulls
  jq -cn --arg head "$head" '{number:20,head:$head,created_at:"2020-01-01T00:00:00Z",queueLabel:true}' >> pulls
  python3 -I "$repo/tools/batch_routes.py" feedback "$snapshot" pulls | jq -e '. == {queued:1,add:[12],remove:[20]}' >/dev/null
  echo '{"12":true}' > st_verdict.json
  python3 -I "$repo/tools/batch_routes.py" feedback "$snapshot" pulls | jq -e '.queued == 0 and .add == []' >/dev/null
)
active=$(python3 -I "$repo/tools/batch_routes.py" active "$snapshot" 16)
SHARD=${active:1:${#active}-2}; SHARDS=16
[[ $SHARD =~ ^[0-9]+$ ]]
checkpoint() {
  local blob tree commit
  blob=$(g hash-object -w "$snapshot")
  tree=$(printf '100644 blob %s\tproof-queue.tsv\n' "$blob" | g mktree)
  commit=$(g commit-tree "$tree" -m checkpoint)
  g update-ref refs/heads/merger-state "$commit"
}
checkpoint
WS="$dir/worker"; BC="$dir/work"
git clone -q --branch main "$dir/base" "$WS"
sed '/^case "$CMD" in/,$d' "$repo/tools/batch_check.sh" > "$dir/functions"
source "$dir/functions"
load_queue
declare -a LANE_ITEM=()
[[ $(pick 0) == "12 $head $merge" ]]
fetch_assignment 12 "$head" "$merge"
if fetch_assignment 12 "$base" "$merge"; then exit 1; fi
SHARD=$(( (SHARD + 1) % SHARDS )); load_queue
[[ -z $(pick 0) ]]

# A stale or malformed checkpoint leaves the previous files intact.
cp "$BC/open.txt" "$dir/previous"
sed -i '1s/.*/1/' "$snapshot"; checkpoint
if load_queue 2>/dev/null; then exit 1; fi
cmp "$dir/previous" "$BC/open.txt"
{ date +%s; echo malformed; } > "$snapshot"; checkpoint
if load_queue 2>/dev/null; then exit 1; fi
cmp "$dir/previous" "$BC/open.txt"

# A delivered revision disappears. A new head with a stale merge is kept
# pending until GitHub supplies its new merge; it cannot receive the old verdict.
WS="$dir/index"; BC="$dir/discovery"
touch "$MERGER_DONE/pr.12.$head"
bash "$repo/tools/batch_check.sh" queue "$snapshot"
[[ $(python3 -I "$repo/tools/batch_routes.py" active "$snapshot" 16) == '[]' ]]
g update-ref refs/pull/12/head "$base"
bash "$repo/tools/batch_check.sh" queue "$snapshot"
grep -q $'\t?$' "$snapshot"
echo 'Shared proof queue: routing, revision changes, receipts and recovery passed.'
