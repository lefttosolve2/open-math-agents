#!/usr/bin/env bash
# Exercise prepare with real Git and Lean. The lint stub supplies a checked
# import so this test isolates source selection and needs no Mathlib build.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
export BC="$T/bc" WS="$T/ws" OMA_FC="$T/fc" OMA_BATCH_SPARSE_SOURCES=1
export ELAN_HOME=${ELAN_HOME:-$HOME/.elan}
mkdir -p "$OMA_FC"
lean --version >/dev/null
echo "${ELAN_TOOLCHAIN:?set to the pinned checker toolchain}" > "$OMA_FC/lean-toolchain"
export GIT_AUTHOR_NAME=test GIT_AUTHOR_EMAIL=t@example.org GIT_COMMITTER_NAME=test GIT_COMMITTER_EMAIL=t@example.org
git init -q -b main "$T/seed"
cd "$T/seed"
mkdir -p tools data statements reductions proofs
cp "$repo"/tools/{oma_stage.lean,proof_checkout.py} tools/
echo '# --batch-lint-only' > tools/check.sh
echo old > data/marker
echo 'import Init -- first' > statements/Parent.lean
echo 'import Init' > statements/Unrelated.lean
echo 'import OMAStatements.S_Parent' > reductions/Child.R1.lean
git add . && git commit -qm old
first=$(git rev-parse HEAD)
echo 'fake submission bytes' > proofs/Child.R1.H1.lean
git add proofs && git commit -qm submission
submission=$(git rev-parse HEAD)
git checkout -q -b next "$first"
git mv statements/{Parent,Replacement}.lean
echo 'import Init -- second' > statements/Replacement.lean
echo 'import OMAStatements.S_Replacement' > reductions/Child.R1.lean
echo new > data/marker
git add . && git commit -qm next
second=$(git rev-parse HEAD)
git config uploadpack.allowFilter true
git clone -q --filter=blob:none --no-checkout "file://$T/seed" "$WS"
git -C "$WS" sparse-checkout set tools data
git -C "$WS" checkout -q --detach "$first"
set -- commit
source <(sed '/^case "\$CMD" in/,$d' "$repo/tools/batch_check.sh")
module=OMAReductions.R_Child_R1
lint_in_sandbox() {
  if [[ -n $advance ]]; then git -C "$WS" checkout -q --detach "$advance"; fi
  jq -n --arg m "$requested" '{ok:true,imports:$m}' > "$1/out/lint.json"
}
run_prepare() {
  local requested="$2" advance="${3:-}" rc=0
  prepare "$1" 1 "$submission" || rc=$?
  [[ $rc == 1 && -f "$1/file" && ! -e "$1/verdict.json" ]]
}
run_prepare "$T/old" "$module" "$second"
[[ -f "$T/old/root/statements/Parent.lean" && ! -e "$T/old/root/statements/Unrelated.lean" ]]
[[ $(git -C "$WS" rev-parse HEAD) == "$second" ]]
run_prepare "$T/new" "$module" & one=$!
run_prepare "$T/fallback" OMAReductions.R_Missing & two=$!
wait "$one"
wait "$two"
[[ $(cat "$T/old/root/data/marker") == old && $(cat "$T/new/root/data/marker") == new ]]
[[ -f "$T/new/root/statements/Replacement.lean" && ! -e "$T/new/root/statements/Parent.lean" ]]
[[ ! -e "$T/new/root/statements/Unrelated.lean" && -f "$T/fallback/root/statements/Unrelated.lean" ]]
cmp "$T/new/root/proofs/Child.R1.H1.lean" "$T/fallback/root/proofs/Child.R1.H1.lean"
[[ ! -e "$WS/statements" && ! -e "$WS/reductions" ]]
test -z "$(git -C "$WS" status --porcelain)"
echo 'PASS private source snapshots across a main refresh, two concurrent checks and full fallback'
