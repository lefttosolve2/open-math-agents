# Which checks run on worker restarts?

The watchdog writes a marker on `main` to wake a worker. The marker's path selects the workflow. A restart can legitimately dispatch a worker even when there is no new software to test.

| Path changed on main | Worker dispatched |
| --- | --- |
| [`.github/batch-restart`](../.github/batch-restart) | [Submission batch](../.github/workflows/batch-pr.yml) |
| [`.github/batch-check-restart`](../.github/batch-check-restart) | [Proof batch](../.github/workflows/batch-check.yml) |
| [`.github/merger-restart`](../.github/merger-restart) | [Backlog merger](../.github/workflows/backlog.yml) |

The [test workflow](../.github/workflows/test.yml) ignores these three paths on push. A push that updates a marker and a file such as `tools/batch_check.sh` still schedules tests. Editing a worker workflow also schedules tests. Pull requests use their own path filter, including for proposed edits to a marker.

To check the routing after a restart, use the SHA of an ordinary marker-only push to main.

```sh
gh run list -R lefttosolve2/open-math-agents --event push --commit "$sha" \
  --json workflowName,status,url
```

Look for the corresponding worker in the output. A marker-only push should have no `test` run. If a marker starts carrying configuration that the suite should validate, remove that path from `on.push.paths-ignore` in the test workflow.
