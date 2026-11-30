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
plan() { python3 -I "$repo/tools/batch_routes.py" plan "$1" 64 "$2" | tr -d '\r'; }
owners=$(python3 -I "$repo/tools/batch_routes.py" active "$snapshot" 64 | tr -d '\r')
[[ $(plan "$snapshot" "") == "$(printf 'shards=%s\nparallelism=64' "$owners")" ]]
[[ $(plan "$snapshot" "16") == "$(printf 'shards=%s\nparallelism=16' "$owners")" ]]
if plan "$snapshot" "65" 2>/dev/null; then exit 1; fi
if plan "$snapshot" "-1" 2>/dev/null; then exit 1; fi
plan "$dir/missing" "" | sed -n 's/^shards=//p' | jq -e 'length == 8 and (unique|length) == 8 and min >= 0 and max < 64' >/dev/null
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
[[ $(SHARED_QUEUE=1 pick 0) == "12 $head $merge" ]]
# Local discovery can defer a fresh merger-owned pass until it expires.
export BATCH_CENSUS="$dir/census" BATCH_PRIMARY=1
mkdir -p "$BATCH_CENSUS"
printf '%s\n12\t%s\n' "$(date +%s)" "$head" > "$BATCH_CENSUS/green-queue.tsv"
[[ -z $(SHARED_QUEUE=0 pick 2) ]]
[[ $(SHARED_QUEUE=1 pick 2) == "12 $head $merge" ]]
sed -i '1s/.*/1/' "$BATCH_CENSUS/green-queue.tsv"
[[ $(SHARED_QUEUE=0 pick 2) == "12 $head $merge" ]]
if fetch_assignment 12 "$base" "$merge"; then exit 1; fi
touch "$BC/worker.done"
GITHUB_ENV="$dir/publish.env" publish
grep -Fxq 'BV_STARTED=drained' "$dir/publish.env"
grep -Fxq 'BV_CHANGED=0' "$dir/publish.env"
WS="$dir/worker" stop >/dev/null
test -f "$BC/pub/done.tsv"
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
export REPO=o/r MERGER_QUEUE="$dir/queue.tsv"
url=https://github.com/o/r/actions/runs/99
printf '99\t%s\t1\t%s\tdate\tsuccess\tcheck-proof #12\t\n' "$head" "$url" > "$MERGER_QUEUE"
bash "$repo/tools/batch_check.sh" queue "$snapshot"
[[ $(wc -l < "$snapshot") == 1 ]]
touch -d '30 minutes ago' "$MERGER_QUEUE"
bash "$repo/tools/batch_check.sh" queue "$snapshot"
grep -Fq "$head" "$snapshot"
id="b12-${head:0:12}"
printf '%s\t%s\t3\t%s#pr-12-%s\tdate\tsuccess\tbatch #12\tbatch\n' "$id" "$head" "$url" "${head:0:12}" > "$MERGER_QUEUE"
bash "$repo/tools/batch_check.sh" queue "$snapshot"
[[ $(wc -l < "$snapshot") == 1 ]]
# A different head, wrong repository or failed check cannot defer this PR.
sed -i 's|github.com/o/r|github.com/other/r|' "$MERGER_QUEUE"
printf '99\t%s\t1\t%s\tdate\tsuccess\tcheck-proof #12\n99\t%s\t1\t%s\tdate\tfailure\tcheck-proof #12\n' "$base" "$url" "$head" "$url" >> "$MERGER_QUEUE"
bash "$repo/tools/batch_check.sh" queue "$snapshot"
grep -Fq "$head" "$snapshot"
: > "$MERGER_QUEUE"
touch "$MERGER_DONE/pr.12.$head"
bash "$repo/tools/batch_check.sh" queue "$snapshot"
[[ $(python3 -I "$repo/tools/batch_routes.py" active "$snapshot" 16) == '[]' ]]
g update-ref refs/pull/12/head "$base"
bash "$repo/tools/batch_check.sh" queue "$snapshot"
grep -q $'\t?$' "$snapshot"
[[ $(python3 -I "$repo/tools/batch_routes.py" active "$snapshot" 64) == '[]' ]]
[[ $(plan "$snapshot" "32") == $'shards=[]\nparallelism=32' ]]

# An offline report can join worker and merger records, including quick decisions
# made during preparation. Timing and identity come from the worker process.
mkdir -p "$dir/result"
echo '{"verdict":"rejected","reason":"invalid path","pr":999,"startedAt":1,"t":2}' > "$dir/result/verdict.json"
start=$(( $(date +%s) - 5 ))
record "$dir/result" 12 "$merge" "$head" "$start"
tail -1 "$BC/verdicts.jsonl" | jq -e --arg head "$head" --argjson start "$start" \
  '.pr == 12 and .head == $head and .startedAt == $start and .t >= $start and .workerSeconds == (.t - .startedAt)' >/dev/null
echo 'Shared proof queue: routing, revision changes, receipts and recovery passed.'
