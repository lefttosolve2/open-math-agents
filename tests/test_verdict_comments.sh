#!/usr/bin/env bash
# Exercise the real verdict worker with an accepted single-file proof and controlled merge outcomes.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
export OMA_SITE=https://example.test REPO=owner/repo HEAD_SHA=aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa RUN_URL=https://example.test/check
unset OMA_ORDER_TICKET OMA_WRITER_TURN GITHUB_WORKSPACE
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
  # Exercise the API path for reading the checked submission.
  if [[ $scenario == local_duplicate ]]; then
    case "$*" in
      "-C base fetch -q --depth 1 origin main"|"-C base cat-file -e FETCH_HEAD:proofs/One.lean") return 0 ;;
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
      if [[ -e inspected && $scenario == moved ]]; then head=bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb; fi
      if [[ -e inspected && $scenario == already_closed || -e closed ]]; then state=closed; fi
      if [[ -e inspected && $scenario == read_fails ]]; then return 1; fi
      touch inspected
      printf '{"state":"%s","merged":false,"base":{"ref":"main"},"head":{"sha":"%s"},"labels":[],"draft":false,"user":{"login":"fixture"}}\n' "$state" "$head" ;;
    "api repos/owner/repo/pulls/42/files")
      local status=added
      [[ $scenario != shorter ]] || status=modified
      printf '[{"filename":"proofs/One.lean","status":"%s"}]\n' "$status" ;;
    "api repos/owner/repo/contents/proofs/One.lean?ref=$HEAD_SHA --jq .content") echo VHJ1ZQo= ;;
    "api repos/owner/repo/contents/proofs/One.lean?ref=main --jq .content") echo VHJ1ZQo= ;;
    "api -X PUT repos/owner/repo/pulls/42/merge -f merge_method=squash -f sha=$HEAD_SHA")
      echo api >> attempts
      case $scenario in
        success|credit_lag) echo '{"merged":true,"sha":"merge-sha"}' ;;
        unmerged) echo '{"merged":false,"message":"merge refused"}' ;;
        graphql*|queued) echo 'Resource not accessible by integration' >&2; return 1 ;;
        *) echo refused >&2; return 1 ;;
      esac ;;
    "pr merge 42 --repo owner/repo --squash --match-head-commit $HEAD_SHA") echo graphql >> attempts ;;
    "api repos/owner/repo/contents/proofs/One.lean?ref=main")
      case $scenario in duplicate|moved|already_closed|read_fails|close_fails|close_races|merged_race|lost_close|queued) return 0 ;; *) return 1 ;; esac ;;
    "api -X PATCH repos/owner/repo/pulls/42 -f state=closed")
      local head=$HEAD_SHA merged=false
      echo patch >> close_attempts
      [[ $scenario != close_fails ]] || return 1
      [[ $scenario != close_races ]] || head=bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb
      [[ $scenario != merged_race ]] || merged=true
      touch closed
      [[ $scenario != lost_close ]] || return 1
      printf '{"state":"closed","merged":%s,"base":{"ref":"main"},"head":{"sha":"%s"}}\n' "$merged" "$head" ;;
    "api repos/owner/repo/issues/42/comments -f body="*)
      if [[ $scenario == success && ! -e credited ]]; then echo premature >> unexpected; fi
      printf '%s\n' "${4#body=}" >> comments ;;
    *) printf '%s\n' "$*" >> unexpected; return 1 ;;
  esac
}
export -f git gh

run() {
  export scenario=$1 REMERGE=${2:-0}
  rm -f comments attempts credited reason.txt remerge.flag stale.flag unexpected inspected closed close_attempts credit-retry
  rm -f writer-receipt.flag credit_attempts.log
  : > comments
  local rc=0
  bash "$root/tools/verdict_one.sh" > worker.log || rc=$?
  [[ $rc == "${3:-0}" && ! -f unexpected ]]
}

run duplicate
[[ $(wc -l < comments) -eq 1 && ! -f credited && ! -e remerge.flag ]]
grep -Fq 'Closed:' comments
grep -Fq 'already on main' reason.txt
[[ -e closed && $(wc -l < close_attempts) -eq 1 ]]
bash "$root/tools/verdict_one.sh" > worker.log
[[ $(wc -l < close_attempts) -eq 1 && $(wc -l < comments) -eq 1 ]]

run local_duplicate
[[ -f closed && ! -f attempts && ! -e remerge.flag ]]
grep -Fq 'already on main' reason.txt

run lost_close
[[ -f closed && $(wc -l < close_attempts) == 1 && ! -e remerge.flag && ! -e credited ]]
grep -Fq 'Closed:' comments

run moved
[[ ! -e closed && ! -f close_attempts && -e stale.flag && ! -s comments && ! -f reason.txt ]]

run already_closed
[[ ! -f close_attempts && ! -s comments && ! -f reason.txt ]]

run read_fails
[[ ! -e closed && ! -f close_attempts && -e remerge.flag && ! -f reason.txt ]]
grep -Fq 'not confirmed closure' comments

run close_fails
[[ ! -e closed && -f close_attempts && -e remerge.flag && ! -f reason.txt ]]
grep -Fq 'not confirmed closure' comments
run close_fails 6
[[ ! -e remerge.flag && ! -f reason.txt ]]
grep -Fq 'maintainer can review' comments

for outcome in close_races merged_race; do
  run "$outcome"
  [[ -e closed && -e stale.flag && ! -e remerge.flag && ! -s comments && ! -f reason.txt ]]
done

run pending
[[ $(wc -l < comments) -eq 1 && ! -f credited && -e remerge.flag ]]
grep -Fq 'will retry automatically' comments
run pending 1
[[ ! -s comments && -e remerge.flag && ! -f credited ]]

run success
[[ $(wc -l < comments) -eq 1 && $(cat attempts) == api && $(cat credited) == merge-sha && ! -e remerge.flag ]]
grep -Fq 'Merged the Lean-checked proof' comments
grep -Fq '[Track credit](https://example.test/a/fixture)' comments

run graphql
[[ $(wc -l < comments) -eq 1 && $(tail -1 attempts) == graphql && $(cat credited) == "$GRAPHQL_MERGE_SHA" ]]
grep -Fq 'Merged the Lean-checked proof' comments

run credit_lag
[[ ! -f credited ]]
grep -Fq 'Track credit' comments
if grep -iq 'credited' comments; then exit 1; fi

run unmerged
[[ ! -f credited && -e remerge.flag ]]
grep -Fq 'will retry automatically' comments

# The queued case has an unrelated main commit ending in "(#42)". Only the
# merged PR and its exact head/base/merge SHA can acknowledge the GraphQL call.
for outcome in queued graphql_unreadable graphql_other_pr graphql_moved graphql_other_base graphql_missing_sha; do
  run "$outcome"
  [[ ! -f credited && -f remerge.flag && $(cat credit-retry) == 42 && ! -e close_attempts ]]
  [[ $(wc -l < comments) -eq 1 ]]
  grep -Fq 'has not yet confirmed' comments
done

touch base/tools/merge_by_git
echo 'echo git-sha' > base/tools/git_merge.sh
run direct
[[ ! -s comments && ! -e attempts && $(cat credited) == git-sha ]]

# The durable writer owns a deferred job. Never fall back to the API or close
# it as a duplicate. A published group records precisely the credited head and merge.
echo '[[ $OMA_WRITER_READY == yes ]] || exit 1; exit 3' > base/tools/git_merge.sh
run deferred 0 1
[[ ! -s comments && ! -e credited && ! -e attempts && ! -e close_attempts && ! -e remerge.flag ]]
echo '[[ $OMA_WRITER_READY == yes ]] || exit 1; touch writer-receipt.flag; echo group-sha' > base/tools/git_merge.sh
echo 'echo "$MERGE_SHA" > credited; echo "{\"ok\": true}"' > base/tools/credit.sh
run journaled
[[ $(cat credited) == group-sha && $(cat credit_attempts.log) == "done 42 $HEAD_SHA group-sha" ]]
[[ ! -s comments && ! -e attempts && ! -e close_attempts ]]

echo 'echo "not shorter" >&2; exit 2' > base/tools/git_merge.sh
run shorter
[[ $(wc -l < comments) -eq 1 && ! -e attempts && ! -f credited ]]
grep -Fq 'at least as short' comments
grep -Fq 'a shorter proof was merged first' reason.txt

echo "Verified confirmed merges, safe duplicate closure, changed heads and transient failures."
