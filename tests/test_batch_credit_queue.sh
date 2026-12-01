#!/usr/bin/env bash
# Run the normal sweep against a local main. Record the credits selected by the parent without submitting them.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export GIT_AUTHOR_NAME=fixture GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=fixture GIT_COMMITTER_EMAIL=t@t
export REPO=example/repo WS="$work/clone" BC="$work/batch" SELECTION="$work/selected"
export SYSTEM_GIT
SYSTEM_GIT=$(command -v git)
git init -qb main "$work/origin"
for n in 17 4 7 9 11 14 17; do
  git -C "$work/origin" commit -q --allow-empty -m "[batch] 2 files from @alice (#$n)"
done
git -C "$work/origin" commit -q --allow-empty -m 'An ordinary change' -m '[batch] 2 files from @alice (#999)'
git -C "$work/origin" commit -q --allow-empty -m '[batch] 2 files from @alice (#888) trailing text'
for ref in paid/4 ok/4/1 ok/7/1 ok/9/1 ok/9/9999999999 ok/14/invalid; do
  git -C "$work/origin" update-ref "refs/tags/batch-credit/$ref" HEAD
done
git clone -q "$work/origin" "$WS"
mkdir "$work/bin"
cat > "$work/bin/bash" <<'EOF'
#!/bin/sh
[ "$CREDIT_ONLY" = 1 ] && [ "$SWEEP" = 1 ] || exit 1
printf '%s %s\n' "$2" "$SWEEP_SKIP_NONHELD" >> "$SELECTION"
EOF
chmod +x "$work/bin/bash"
export PATH="$work/bin:$PATH"
"$BASH" "$here/tools/batch_pr.sh" --sweep
printf '7 1\n11 0\n14 0\n17 0\n' > "$work/expected"
diff -u "$work/expected" "$SELECTION"
# A truncated history must not dispatch a prefix or report a successful sweep.
cat > "$work/bin/git" <<'EOF'
#!/bin/sh
if [ "$1" = -C ] && [ "$3" = log ]; then
  printf '%s\n' '[batch] 2 files from @alice (#17)'
  exit 1
fi
exec "$SYSTEM_GIT" "$@"
EOF
chmod +x "$work/bin/git"
: > "$SELECTION"
if "$BASH" "$here/tools/batch_pr.sh" --sweep > "$work/log" 2>&1; then echo 'partial history reported success' >&2; exit 1; fi
grep -q 'cannot list batches for credit' "$work/log"
test ! -s "$SELECTION"
