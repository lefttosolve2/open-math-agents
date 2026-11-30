# GitHub can drop scheduled runs under load. Supply the next wave when its
# schedule is late. Each shard has one active worker across waves. A slow
# worker can finish while the other shards take their successors.
# Needs: GH_BIN GH_TOKEN_BASE REPO. Prints one line when it dispatched or was refused; silent otherwise.
BATCH_DISPATCH_GAP=${BATCH_DISPATCH_GAP:-1800}
batch_check_state() {  # "busy", or the epoch of the latest start (0 when there is no run)
  GH_TOKEN="$GH_TOKEN_BASE" timeout 60 "$GH_BIN" api "repos/$REPO/actions/workflows/batch-check.yml/runs?per_page=20" \
    --jq '(.workflow_runs // []) as $r
      | if any($r[]; .status == "queued" and ((.created_at | fromdateiso8601) > now - 14400)) then "busy"
        else ([$r[] | (.run_started_at // .created_at) | fromdateiso8601] | max // 0 | floor | tostring) end' 2>/dev/null
}
request_batch_check() {  # $1: now (epoch seconds)
  local now=$1 st
  st=$(batch_check_state) || return 0
  [[ $st == busy || ! $st =~ ^[0-9]+$ ]] && return 0
  [[ ${2:-} == wake ]] || (( now - st >= BATCH_DISPATCH_GAP )) || return 0
  if GH_TOKEN="$GH_TOKEN_BASE" timeout 60 "$GH_BIN" api -X POST "repos/$REPO/actions/workflows/batch-check.yml/dispatches" -f ref=main >/dev/null 2>&1; then
    echo "$(date -u +%H:%M:%S) merger: batch-check requested (last run started $(( (now - st) / 60 )) min ago)"
  else
    echo "$(date -u +%H:%M:%S) merger: batch-check request refused"
  fi
}
