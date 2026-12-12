#!/usr/bin/env bash
# Exercise the live publisher without GitHub, OIDC or a network write.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
ROOT=$(mktemp -d); trap 'rm -rf -- "$ROOT"' EXIT
REPO=sample/test; export ROOT REPO
mkdir -p "$ROOT/work" "$ROOT/base/tools" "$ROOT/done"; cd "$ROOT/work"
cp "$repo/tools/pending_states.py" "$repo/tools/pending_items.py" "$ROOT/base/tools/"
sed -n '/^list_pending_pulls()/,/^}/p; /^pending_workflow_token()/,/^}/p; /^publish_pending()/,/^}/p;
        /^publish_pending_once()/,/^}/p; /^pending_poll()/,/^}/p' "$repo/tools/merger_loop.sh" > publish.sh
source publish.sh
RELOAD=0 CHECK_RELOAD=0
iso() { echo '2020-01-01T00:00:00Z'; }
gh() {
  case "$2" in
    graphql)
      if [[ ${PENDING_ORDERED_PUBLICATION:-} == 1 ]]; then echo listing >> "$ROOT/ordering"; fi
      if [[ $RELOAD == 1 ]]; then touch "$ROOT/reload-listed"; return 1; fi
      local first=1
      [[ " $* " != *" after=p100 "* ]] || first=0
      if (( first )); then
        head -100 "$ROOT/open"
      elif [[ ${FAIL_PAGE:-0} == 1 ]]; then return 1
      elif [[ ${FLAKY_PAGE:-0} == 1 && ! -e "$ROOT/retried" ]]; then
        touch "$ROOT/retried"; echo 'HTTP 503' >&2; return 1
      else tail -n +101 "$ROOT/open"; fi > "$ROOT/page"
      jq -s --argjson reopened "${REOPENED:-0}" --argjson first "$first" --argjson remaining "${GRAPH_BUDGET:-1000}" '{
        data:{rateLimit:{remaining:$remaining}, repository:{pullRequests:{
          pageInfo:{hasNextPage:($first == 1),endCursor:"p100"},
          nodes:map({number,title,baseRefName:"main",headRefOid:.head,createdAt:.created_at,author:{login:.by,__typename:"User"},
            labels:{nodes:(if .number==$reopened then [{name:"filed-early-reopened"}] else [] end),pageInfo:{hasNextPage:.review}}})
        }}}}' "$ROOT/page" ;;
    */issues/103/labels*) printf 'false\ntrue\n' ;;   # two pages of labels; never pulls/<n> (it computes mergeability)
    *'status=queued'*) echo 123 ;;
    *) return 1 ;;
  esac
}
curl() {
  case " $* " in
    *"audience=lefttosolve.com"*) echo '{"value":"fixture"}' ;;
    *" @reserve_post.json "*)
      jq -e '.reservePublication == true and .oidc == "fixture"' reserve_post.json >/dev/null || return 1
      echo reserve >> "$ROOT/ordering"
      [[ ${DENY_RESERVATION:-} == 1 ]] && return 1
      echo '{"ticket":"local-test"}' ;;
    *" @recover_post.json "*)
      echo call >> "$ROOT/recovery_calls"
      cp "$ROOT/old_publication" recovered.jsonl ;;
    *)
      if [[ ${PENDING_ORDERED_PUBLICATION:-} == 1 ]]; then
        echo '{"ok":true,"ordered":true}'
      elif [[ $CHECK_RELOAD == 1 ]]; then
        # A replacement poller starts in a separate work directory during the POST.
        ( RELOAD=1; pending_poll )
        echo '{"ok":true,"mirrored":false}'
      else
        echo '{"ok":true}'
      fi
      cp pending_post.json "$ROOT/posted" ;;
  esac
}
awk 'BEGIN {for (i=1;i<=103;i++) printf "{\"number\":%d,\"title\":\"proof: p-%d\",\"created_at\":\"2021-01-01\",\"by\":\"submitter\",\"review\":%s}\n",i,i,(i==103?"true":"false")}' > "$ROOT/open"
{ seq 10000 45000; echo 1; echo 2; echo 3; } > "$ROOT/rejected.txt"
printf '11\tx\t1\turl\ttime\tsuccess\tcheck-proof #1\n' > "$ROOT/prev_inprog.tsv"
printf 'b2\tx\t3\turl\ttime\tsuccess\tbatch #2\n' > "$ROOT/queue.tsv"
printf '{"pr":3,"reason":"fix this"}\n' > "$ROOT/reasons.jsonl"
touch "$ROOT/verdicts.log"
sleep() { :; }
FLAKY_PAGE=1 publish_pending
[[ -e "$ROOT/retried" ]]
jq -e '(.items|length) == 100 and (.prs|length) == 103 and
       .prs[0].st == "checking" and .prs[1].st == "verdict" and
       .prs[2].reason == "fix this" and .prs[102].st == "review" and
       .items[0].id == "p-4" and .queue.queued == 123' "$ROOT/posted" >/dev/null
# each desk row names its author; no batch list (tools/taken_batches.sh absent): no batchesAt, as an older merger
jq -e '(.items|all(.by == "submitter")) and (has("batchesAt")|not) and (.items|all(has("f")|not))' "$ROOT/posted" >/dev/null
# A new revision has its own checking, queue and desk status. Rows carried
# over from an old index keep their previous behavior until refreshed.
sha=$(printf '%040d' 123)
older=$(printf '%040d' 456)
jq -c --arg h "$sha" 'if .number <= 3 then .head=$h else . end' "$ROOT/open" > "$ROOT/revised"
mv "$ROOT/revised" "$ROOT/open"
touch "$ROOT/done/pr.1.$older" "$ROOT/done/pr.2.$older" "$ROOT/done/pr.3.$older" "$ROOT/done/pr.3.$sha"
printf '10\t%s\t1\turl\ttime\tsuccess\tcheck-proof #1\n' "$older" > "$ROOT/prev_inprog.tsv"
printf '12\t%s\t1\turl\ttime\tsuccess\tcheck-proof #2\n' "$sha" > "$ROOT/queue.tsv"
publish_pending
jq -e '(.items|map(.pr)|index(1)) != null and (.items|map(.pr)|index(2)) != null and
       (.items|map(.pr)|index(3)) == null and (.prs[0]|has("st")|not) and
       .prs[1].st == "verdict" and .prs[2].st == "rejected"' "$ROOT/posted" >/dev/null
# A cold publisher can recover verified reasons without writing to the queue.
# A truncated recovery retains the prior publication for one retry, and a
# prolonged failure still lets fresh submissions through.
unset FLAKY_PAGE
ACTIONS_ID_TOKEN_REQUEST_URL=https://fixture.invalid; ACTIONS_ID_TOKEN_REQUEST_TOKEN=fixture
cp "$ROOT/posted" "$ROOT/prior"
echo '{"pr":3,"reason":"incomplete"}' > "$ROOT/old_publication"
if publish_pending; then exit 1; fi
cmp "$ROOT/posted" "$ROOT/prior"
publish_pending
[[ ! -e "$ROOT/reasons.recovered.jsonl" ]]
jq -e '.prs[2].st == "rejected" and (.prs[2]|has("reason")|not)' "$ROOT/posted" >/dev/null

# The same PR number and the same head must match independently. Legacy
# journal rows are still readable but cannot acquire a recovery binding.
jq -cn --arg head "$older" '{pr:1,head:$head,reason:"previous revision"}' > "$ROOT/old_publication"
jq -cn --arg head "$sha" '{pr:3,head:$head,reason:"verified older worker"}' >> "$ROOT/old_publication"
echo '{"complete":2}' >> "$ROOT/old_publication"
publish_pending
jq -e --arg h "$sha" '.prs[2].reason=="verified older worker" and .prs[2].reasonHead==$h and
    (.prs[0]|has("reason")|not)' "$ROOT/posted" >/dev/null
[[ $(wc -l < "$ROOT/recovery_calls") -eq 3 ]]
jq -cn --arg head "$sha" '{pr:3,head:$head,reason:"updated feedback"}' >> "$ROOT/reasons.jsonl"
publish_pending
jq -e '.prs[2].reason=="updated feedback"' "$ROOT/posted" >/dev/null
[[ $(wc -l < "$ROOT/recovery_calls") -eq 3 ]]

# A later reviewed revision can have a receipt but no recorded reason yet.
third=$(printf '%040d' 789)
jq -c --arg h "$third" 'if .number==3 then .head=$h else . end' "$ROOT/open" > "$ROOT/new"
mv "$ROOT/new" "$ROOT/open"
touch "$ROOT/done/pr.3.$third"
publish_pending
jq -e '.prs[2].st=="rejected" and (.prs[2]|has("reason")|not)' "$ROOT/posted" >/dev/null
unset ACTIONS_ID_TOKEN_REQUEST_URL ACTIONS_ID_TOKEN_REQUEST_TOKEN
rm "$ROOT/posted"
FAIL_PAGE=1; if publish_pending; then exit 1; fi
[[ ! -e "$ROOT/posted" ]]
FAIL_PAGE=0
if GRAPH_BUDGET=100 publish_pending; then exit 1; fi
[[ ! -e "$ROOT/posted" ]]
touch "$ROOT/budget_low"
if publish_pending; then exit 1; fi
[[ ! -e "$ROOT/posted" ]]
# The desk's taken list (12 Dec): a "[batch]" pull request counts file by file from the batch job's shared list (only a
# batch still open in the listing), a passed check holds its problem whatever its age, and batchesAt is posted.
rm -f "$ROOT/budget_low"
printf '{"number":200,"title":"[batch] 2 files","created_at":"2021-01-01","by":"batcher","review":false}\n' >> "$ROOT/open"
cat > "$ROOT/base/tools/taken_batches.sh" <<'SH'
printf '200 batcher 1600000000\n201 gone 1600000000\n' > "$2"
printf '200\tproofs/q-1.lean\n200\tstatements/q-2.lean\n201\tproofs/q-9.lean\n' > "$2.paths"
echo 1765540000 > "$2.at"
SH
publish_pending
jq -e '.batchesAt == "2025-12-12T11:46:40Z" and
       ([.items[] | select(.pr == 200) | [.id, .f, .by]] == [["q-1", "proofs/q-1.lean", "batcher"], ["q-2", "statements/q-2.lean", "batcher"]]) and
       ([.items[] | select(.id == "q-9")] == []) and
       ([.prs[] | select(.pr == 200)] | length) == 1' "$ROOT/posted" >/dev/null
# a failing batch list: published without batch rows nor batchesAt (fail open)
printf 'exit 1\n' > "$ROOT/base/tools/taken_batches.sh"
publish_pending
jq -e '(has("batchesAt")|not) and ([.items[] | select(.pr == 200)] == [])' "$ROOT/posted" >/dev/null
echo 'Complete paginated reports, status precedence, large rejection sets and failed reads passed.'

rm -f "$ROOT/budget_low"
now=$(date -u +%s)
for i in {1..10}; do echo "$now $i"; done > "$ROOT/verdicts.log"
publish_pending
jq -e '.queue.perHour == null and (.prs[0]|has("kind")|not)' "$ROOT/posted" >/dev/null
for i in {1..6} 6; do echo "$now $i.$sha"; done > "$ROOT/profile-verdicts.log"
echo "$now 22.a" >> "$ROOT/profile-verdicts.log"
echo "$now 23.$sha extra" >> "$ROOT/profile-verdicts.log"
echo "$((now+60)) 20.$sha" >> "$ROOT/profile-verdicts.log"
echo "$((now-3601)) 21.$sha" >> "$ROOT/profile-verdicts.log"
PROFILE_SINCE=$((now-120))
publish_pending
jq -e '.queue.perHour == null' "$ROOT/posted" >/dev/null
PROFILE_SINCE=$((now-3601))
publish_pending
jq -e '.queue.perHour == 6 and .queue.verdictsOnly == true' "$ROOT/posted" >/dev/null
# A previous rejection can survive reopening on the very same head.
# The shared st remains unchanged, the profile receives uncertainty.
touch "$ROOT/done/pr.3.$third"
jq -cn --arg h "$third" '{pr:3,head:$h,reason:"historical refusal"}' >> "$ROOT/reasons.jsonl"
REOPENED=3
publish_pending
jq -e '.prs[2].st == "rejected" and .prs[2].uncertain and .prs[2].reason == "historical refusal" and
       (.items|map(.pr)|index(3)) == null' "$ROOT/posted" >/dev/null

echo '2 # held' > "$ROOT/base/tools/merger_hold.txt"
publish_pending
jq -e '.prs[1].uncertain and .prs[1].st == "verdict"' "$ROOT/posted" >/dev/null

# Test the real loop with one iteration per poller, without timers or network.
sleep() {
  echo "$1" >> "$ROOT/intervals"
  END=0
  # A competing poller still has the lock during the nested retry.
  if [[ $RELOAD != 1 ]]; then ( flock -n 8 ) 8>>"$ROOT/pending-publish.lock"; fi
}
END=$(( $(date -u +%s) + 3600 ))
rm "$ROOT/posted"
( CHECK_RELOAD=1; pending_poll )
[[ ! -e "$ROOT/reload-listed" && -s "$ROOT/posted" ]]
grep -q 'publication lock unavailable' "$ROOT/merger_out.txt"
rm "$ROOT/posted"
( FAIL_PAGE=1; pending_poll )
[[ ! -e "$ROOT/posted" ]]
( pending_poll )
[[ -s "$ROOT/posted" ]]
[[ $(grep -c 'legacy desk mirror failed' "$ROOT/merger_out.txt") == 1 ]]
printf '180\n900\n180\n900\n' | cmp - "$ROOT/intervals"
echo 'Reload contention, mirror warning, retry and publication lock release passed.'

# A shared reservation fences older pollers before any listing. Failure
# must neither consume a listing nor downgrade to an unreserved POST.
ACTIONS_ID_TOKEN_REQUEST_URL=https://fixture.invalid
ACTIONS_ID_TOKEN_REQUEST_TOKEN=fixture
rm "$ROOT/posted"
if DENY_RESERVATION=1 PENDING_ORDERED_PUBLICATION=1 publish_pending_once; then exit 1; fi
[[ ! -e "$ROOT/posted" && $(cat "$ROOT/ordering") == reserve ]]
PENDING_ORDERED_PUBLICATION=1 publish_pending_once
jq -e '.publicationTicket == "local-test"' "$ROOT/posted" >/dev/null
printf 'reserve\nreserve\nlisting\n' | cmp - <(head -3 "$ROOT/ordering")
echo 'Reservation before listing and refusal without downgrade passed.'
