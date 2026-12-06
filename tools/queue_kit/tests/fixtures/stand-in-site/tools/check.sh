#!/usr/bin/env bash
# Test stand-in for the site's tools/check.sh: the same arguments and the same verdict file, no Lean.
# The verdict follows the marker line "-- stub: <kind>" in the checked file.
set -uo pipefail
FILE="$1"; OUT="$2"
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
SRC="$ROOT/$FILE"
mark="$(grep -o 'stub: [a-z]*' "$SRC" | head -1 | cut -d' ' -f2)"
emit() { python3 -I -c 'import json,sys; print(json.dumps({"verdict": sys.argv[1], "reason": sys.argv[2], "log": sys.argv[3]}))' "$1" "$2" "$3" > "$OUT"; }
case "$mark" in
  pass) emit accepted "kernel accepted; axioms within propext, Classical.choice, Quot.sound" "OMASubmission_$$.lean: 'OMA.solution' depends on axioms: [propext]"; exit 0 ;;
  lint) emit rejected "lint: the file runs code at compile time" ""; exit 1 ;;
  fail) emit rejected "does not compile" "OMASubmission_$$.lean:3:2: error: unknown identifier"; exit 1 ;;
  load)
    # Fails while another check runs beside it, passes alone (a check starved of memory or time).
    # It waits up to 3 s for another check to start beside it.
    S="$(cat "$ROOT/data/stub_state")"; mkdir -p "$S/running"; touch "$S/running/$$"; n=1
    for _ in $(seq 30); do n=$(ls "$S/running" | wc -l | tr -d ' '); [ "$n" -gt 1 ] && break; sleep 0.1; done
    sleep 0.5; rm -f "$S/running/$$"
    if [ "$n" -gt 1 ]; then emit rejected "timeout: over 30 minutes" "killed"; exit 1; fi
    emit accepted "kernel accepted; axioms within propext, Classical.choice, Quot.sound" "ok"; exit 0 ;;
  net)
    # Tries the test's local listener; the sandbox must refuse the connection.
    P="$(cat "$ROOT/data/stub_port")"
    if python3 -I -c 'import socket,sys; socket.create_connection(("127.0.0.1", int(sys.argv[1])), 2)' "$P" 2>/dev/null; then
      emit accepted "network reachable" ""; else emit rejected "no network" ""; fi; exit 0 ;;
  *) emit fault "no stub marker" ""; exit 2 ;;
esac
