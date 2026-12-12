#!/usr/bin/env bash
# Exercise the real verdict worker with an accepted single-file proof and controlled merge outcomes.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
export OMA_SITE=https://example.test REPO=owner/repo HEAD_SHA=aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa RUN_URL=https://example.test/check
unset OMA_ORDER_TICKET OMA_WRITER_TURN GITHUB_WORKSPACE OMA_ORDER_MODE OMA_WRITER_SPACING
export GH_GET_PAUSE=0 GIT_ALLOW_PROTOCOL=file
mkdir -p base/data base/tools artifact
echo 42 > artifact/pr.txt
echo '{"verdict":"accepted"}' > artifact/verdict.json
echo '{"problems":[]}' > base/data/catalog.json
cat > base/tools/lint.py <<'PYTHON'
print('{"type":"proof","kind":"open","polarity":"proof"}')
PYTHON
echo 'print("shorter 50 100")' > base/tools/prooflen.py
echo '[[ $scenario != credit_lag ]] || exit 1; echo "$MERGE_SHA" > credited' > base/tools/credit.sh
export GRAPHQL_MERGE_SHA=cccccccccccccccccccccccccccccccccccccccc
export RELINT="$work/relint.json" CREDIT_RETRY_FILE="$work/credit-retry"

git() {
  if [[ $scenario == recovered ]]; then command git "$@"; return; fi
  # Exercise the API path for reading the checked submission.
  if [[ $scenario == local_duplicate ]]; then
    case "$*" in
      "-C base fetch -q --depth 1 origin main") return 0 ;;
      "-C base rev-parse --verify FETCH_HEAD^{commit}") echo "$GRAPHQL_MERGE_SHA"; return 0 ;;
      "-C base ls-tree --name-only $GRAPHQL_MERGE_SHA -- proofs/One.lean") echo proofs/One.lean; return 0 ;;
      *) return 1 ;;
    esac
  fi
  [[ $scenario == graphql || $scenario == queued ]] || return 1
  case "$*" in
    "-C base fetch -q --depth 100 origin main") return 0 ;;
    "-C base log -100 --format=%H %s FETCH_HEAD") echo 'bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb unrelated title (#42)' ;;
    *) return 1 ;;
  esac
}
gh() {
  case "$*" in
    "api repos/owner/repo/pulls/42")
      if [[ -e inspected && $scenario == graphql* ]]; then
        local number=42 head=$HEAD_SHA base=main sha=$GRAPHQL_MERGE_SHA
        case $scenario in
          graphql_unreadable) return 1 ;;
          graphql_other_pr) number=43 ;;
          graphql_moved) head=bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb ;;
          graphql_other_base) base=other ;;
          graphql_missing_sha) sha="" ;;
        esac
        jq -n --argjson number "$number" --arg base "$base" --arg head "$head" --arg sha "$sha" \
          '{number:$number,state:"closed",merged:true,base:{ref:$base},head:{sha:$head},merge_commit_sha:$sha,user:{login:"fixture"}}'
        return 0
      fi
      local state=open head=$HEAD_SHA
      touch inspected
      printf '{"state":"%s","merged":false,"base":{"ref":"main"},"head":{"sha":"%s"},"labels":[],"draft":false,"user":{"login":"fixture"}}\n' "$state" "$head" ;;
    "api repos/owner/repo/commits/$GRAPHQL_MERGE_SHA")
      local title="Fixture (#42)"
      if [[ $scenario == graphql_other_commit ]]; then title="Other submission (#32)"; fi
      jq -n --arg sha "$GRAPHQL_MERGE_SHA" --arg title "$title" '{sha:$sha,parents:[{}],commit:{message:$title}}' ;;
    "api repos/owner/repo/pulls/42/files")
      local status=added
      [[ $scenario != shorter ]] || status=modified
      printf '[{"filename":"proofs/One.lean","status":"%s"}]\n' "$status" ;;
    "api repos/owner/repo/contents/proofs/One.lean?ref=$HEAD_SHA --jq .content") echo VHJ1ZQo= ;;
    "api repos/owner/repo/contents/proofs/One.lean?ref=main --jq .content") echo VHJ1ZQo= ;;
    "api -X PUT repos/owner/repo/pulls/42/merge -f merge_method=squash -f sha=$HEAD_SHA")
      echo api >> attempts
      case $scenario in
        success|credit_lag|notice_lag) echo '{"merged":true,"sha":"dddddddddddddddddddddddddddddddddddddddd"}' ;;
        rest_missing_sha) echo '{"merged":true}' ;;
        rest_unknown) echo '{"sha":"dddddddddddddddddddddddddddddddddddddddd"}' ;;
        unmerged) echo '{"merged":false,"message":"merge refused"}' ;;
        graphql*|queued) echo 'Resource not accessible by integration' >&2; return 1 ;;
        *) echo refused >&2; return 1 ;;
      esac ;;
    "pr merge 42 --repo owner/repo --squash --match-head-commit $HEAD_SHA") echo graphql >> attempts ;;
    "api repos/owner/repo/contents/proofs/One.lean?ref=main")
      case $scenario in duplicate|queued) return 0 ;; *) return 1 ;; esac ;;
    "api repos/owner/repo/issues/42/comments -f body="*)
      if [[ $scenario == notice_lag ]]; then return 1; fi
      if [[ $scenario == success && ! -e credited ]]; then echo premature >> unexpected; fi
      printf '%s\n' "${4#body=}" >> comments ;;
    *) printf '%s\n' "$*" >> unexpected; return 1 ;;
  esac
}
export -f git gh

run() {
  export scenario=$1 REMERGE=${2:-0}
  rm -f comments attempts credited reason.txt remerge.flag stale.flag unexpected inspected credit-retry
  rm -f writer-receipt.flag credit_attempts.log
  : > comments
  local rc=0
  bash "$root/tools/verdict_one.sh" > worker.log || rc=$?
  [[ $rc == "${3:-0}" && ! -f unexpected ]]
}

# A duplicate gets one accurate result and stays available to the existing safeguarded sweep.
for outcome in duplicate local_duplicate; do
  run "$outcome"
  [[ $(wc -l < comments) -eq 1 && ! -f credited && ! -e remerge.flag ]]
  [[ $outcome != local_duplicate || ! -e attempts ]]
  grep -Fq 'did not confirm a merge' comments
  grep -Fq 'already on main' reason.txt
done

run pending
[[ $(wc -l < comments) -eq 1 && ! -f credited && -e remerge.flag ]]
grep -Fq 'will retry automatically' comments
run pending 1
[[ ! -s comments && -e remerge.flag && ! -f credited ]]

run success
[[ $(wc -l < comments) -eq 1 && $(cat attempts) == api && $(cat credited) == dddddddddddddddddddddddddddddddddddddddd && ! -e remerge.flag ]]
grep -Fq 'Merged the Lean-checked proof' comments
grep -Fq '[Track credit](https://example.test/a/fixture)' comments

run graphql
[[ $(wc -l < comments) -eq 1 && $(tail -1 attempts) == graphql && $(cat credited) == "$GRAPHQL_MERGE_SHA" ]]
grep -Fq 'Merged the Lean-checked proof' comments

run notice_lag
[[ -f credited && ! -e remerge.flag && ! -s comments ]]

run credit_lag
[[ ! -f credited ]]
grep -Fq 'Track credit' comments
if grep -iq 'credited' comments; then exit 1; fi

run unmerged
[[ ! -f credited && -e remerge.flag ]]
grep -Fq 'will retry automatically' comments

# The queued case has an unrelated main commit ending in "(#42)". Only the
# merged PR and its exact head/base/merge SHA can acknowledge the GraphQL call.
for outcome in queued graphql_unreadable graphql_other_pr graphql_moved graphql_other_base graphql_missing_sha graphql_other_commit rest_missing_sha rest_unknown; do
  run "$outcome"
  [[ ! -f credited && -f remerge.flag && $(cat credit-retry) == 42 ]]
  [[ $(wc -l < comments) -eq 1 ]]
  grep -Fq 'has not yet confirmed' comments
done

run queued 6
[[ ! -e remerge.flag && ! -f credited && $(cat credit-retry) == 42 ]]
grep -Fq 'A maintainer can review it' comments

# With paced writes, the REST and GraphQL calls happen in separate review passes.
# Neither the delay nor a queued GraphQL response can acknowledge the merge.
(
  export GITHUB_WORKSPACE="$work" OMA_WRITER_SPACING=1 OMA_WRITER_CLOCK="$work/push-clock" OMA_ORDER_ROW="$work/rows/123"
  mkdir -p base/.github rows
  echo 91 > base/.github/merger-push-gap
  cp "$root/tools/merger_spacing.sh" base/tools/
  echo 0 > "$OMA_WRITER_CLOCK"
  run graphql 0 1
  [[ $(cat attempts) == api && -e rows/.graphql-merge/123 && ! -e credited && ! -s comments ]]
  echo 0 > "$OMA_WRITER_CLOCK"
  run queued
  [[ $(cat attempts) == graphql && ! -e credited && -e remerge.flag && $(cat credit-retry) == 42 ]]
  echo 0 > "$OMA_WRITER_CLOCK"
  run graphql
  [[ $(cat attempts) == graphql && $(cat credited) == "$GRAPHQL_MERGE_SHA" ]]
  grep -Fq 'Merged the Lean-checked proof' comments
)

touch base/tools/merge_by_git
echo 'echo git-sha' > base/tools/git_merge.sh
run direct
[[ ! -s comments && ! -e attempts && $(cat credited) == git-sha ]]

# The durable writer owns a deferred job. Never fall back to the API or close
# it as a duplicate. A published group records precisely the credited head and merge.
echo '[[ $OMA_WRITER_READY == yes ]] || exit 1; exit 3' > base/tools/git_merge.sh
run deferred 0 1
[[ ! -s comments && ! -e credited && ! -e attempts && ! -e remerge.flag ]]
echo '[[ $OMA_WRITER_READY == yes ]] || exit 1; touch writer-receipt.flag; echo group-sha' > base/tools/git_merge.sh
echo 'echo "$MERGE_SHA" > credited; echo "{\"ok\": true}"' > base/tools/credit.sh
run journaled
[[ $(cat credited) == group-sha && $(cat credit_attempts.log) == "done 42 $HEAD_SHA group-sha" ]]
[[ ! -s comments && ! -e attempts ]]

echo 'echo "not shorter" >&2; exit 2' > base/tools/git_merge.sh
run shorter
[[ $(wc -l < comments) -eq 1 && ! -e attempts && ! -f credited ]]
grep -Fq 'at least as short' comments
grep -Fq 'a shorter proof was merged first' reason.txt

# A group push can reach main despite its error response. An existing path belonging
# to this exact two-parent merge must receive credit instead of a duplicate closure.
command git init -q -b main landed
command git -C landed config user.name Fixture
command git -C landed config user.email fixture@example.test
command git -C landed commit -q --allow-empty -m base
command git -C landed checkout -qb submitted
mkdir -p landed/proofs
echo True > landed/proofs/One.lean
command git -C landed add proofs/One.lean
command git -C landed commit -qm submitted
HEAD_SHA=$(command git -C landed rev-parse HEAD)
command git -C landed checkout -q main
command git -C landed merge -q --no-ff -m 'landed (#42)' submitted
command git -C base init -q
command git -C base remote add origin "file://$work/landed"
run recovered
[[ -e merged-earlier.flag && $(cat credited) == "$(command git -C landed rev-parse HEAD)" ]]
[[ ! -e attempts && ! -e reason.txt && ! -s comments ]]

echo "Verified confirmed merges, duplicate notices, paced retries, recovered landed commits and credit."
