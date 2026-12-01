#!/usr/bin/env bash
# tools/sweep_gate.sh: closing needs a well-formed, unexpired "apply" line; anything else is the default dry run.
set -u
cd "$(dirname "$0")/.." || exit 1
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
fail=0 now=1800000000
check() {  # <name> <file content or -missing-> <expected args, space separated>
  local name=$1 content=$2 want=$3 got
  if [[ $content == -missing- ]]; then rm -f "$t/c"; else printf '%s' "$content" > "$t/c"; fi
  got=$(bash tools/sweep_gate.sh "$t/c" "$now" | tr '\n' ' ' | sed 's/ $//')
  if [[ $got == "$want" ]]; then echo "ok: $name"; else echo "FAIL: $name: got '$got', want '$want'"; fail=1; fi
}
check "no control file" -missing- "--max-pages 5"
check "empty file" "" "--max-pages 5"
check "apply, unexpired" "apply 20 200 1800003600"$'\n' "--max-pages 20 --apply --limit 200"
check "apply, no newline" "apply 3 50 1800003600" "--max-pages 3 --apply --limit 50"
check "dry with more pages" "dry 30 1 1800003600"$'\n' "--max-pages 30"
check "apply, expired" "apply 20 200 1799999999"$'\n' "--max-pages 5"
check "apply, expiring now" "apply 20 200 1800000000"$'\n' "--max-pages 5"
check "limit above 500" "apply 20 501 1800003600"$'\n' "--max-pages 5"
check "zero pages" "apply 0 200 1800003600"$'\n' "--max-pages 5"
check "100 pages" "apply 100 200 1800003600"$'\n' "--max-pages 5"
check "extra field" "apply 20 200 1800003600 x"$'\n' "--max-pages 5"
check "unknown mode" "close 20 200 1800003600"$'\n' "--max-pages 5"
check "expiry in ms" "apply 20 200 1800003600000"$'\n' "--max-pages 5"
check "flag injection" "apply --thorough 200 1800003600"$'\n' "--max-pages 5"
exit $fail
