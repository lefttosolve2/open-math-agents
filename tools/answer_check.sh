#!/usr/bin/env bash
# CHECK for tools/site_batch.sh: `answer_check.sh commit <workdir> <receipt> <commit>`, the arguments of
# tools/batch_check.sh commit. A file that a verified queue answer covers takes the answer's verdict; every other file,
# and every file the answer cannot apply to, goes to tools/batch_check.sh commit unchanged (tools/queue_kit/answer_check.py,
# docs/queue-kit.md).
exec python3 -I "$(cd "$(dirname "$0")" && pwd)/queue_kit/answer_check.py" "$@"
