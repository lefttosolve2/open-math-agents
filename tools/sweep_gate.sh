#!/usr/bin/env bash
# Arguments for tools/sweep_dead.py in the scheduled run (.github/workflows/sweep-dead.yml), from the control file
# .github/sweep-dead: one line "MODE PAGES LIMIT EXPIRY".
#   MODE    dry (report only) or apply (close)
#   PAGES   pages of 100 open pull requests to read, oldest first, 1-99 (GITHUB_TOKEN allows about 1,000 calls an hour)
#   LIMIT   most pull requests closed in one run, 1-500
#   EXPIRY  Unix seconds; after it the run is a dry run again
# A missing, malformed or expired file gives the default: a dry run over 5 pages. Closing therefore needs a deliberate,
# time-boxed line on main, like the merger's trial files. Prints the arguments, one per line.
# Usage: tools/sweep_gate.sh <control file> [now]
set -uo pipefail
file=${1:-.github/sweep-dead}
now=${2:-${EPOCHSECONDS:-$(date -u +%s)}}
default() { printf '%s\n' --max-pages 5; exit 0; }
[[ -r $file ]] || default
mode="" pages="" limit="" expiry="" extra=""
read -r mode pages limit expiry extra < "$file" || [[ -n $mode ]] || default
[[ -z $extra && $pages =~ ^[1-9][0-9]?$ && $limit =~ ^[1-9][0-9]{0,2}$ && $expiry =~ ^[1-9][0-9]{9}$ ]] || default
(( limit <= 500 && now < expiry )) || default
case $mode in
  dry) printf '%s\n' --max-pages "$pages" ;;
  apply) printf '%s\n' --max-pages "$pages" --apply --limit "$limit" ;;
  *) default ;;
esac
