# Hosted full coordinator planner

This runner makes the existing Python coordinator usable when a session can reach GitHub but cannot start a local shell. It runs the original, pinned `coordination.py` on a GitHub runner. It prepares a proposal; it does not acquire a lease, change CONTROL, move a branch, open a proof PR, or publish a result.

The worker-only JavaScript adapter remains unchanged. This runner does not extend that adapter or replace the original coordinator's target, generation, evidence, or publication rules.

## Isolation and source identity

The workflow runs only for pushes to `research/math-fleet-coordinator-host` in `tharunekam/open-math-agents` that change this directory or its workflow. It has only `contents: read`. It does not check out the repository, store credentials in git, or call a GitHub mutation endpoint.

The workflow fetches the driver, tests, and request at the immutable push commit. It fetches the original coordinator at:

- Commit: `95e0cd5dde9320d65cb3f833b3f76531f3d1c4ff`
- Path: `research/math-fleet/tools/coordination.py`
- Git blob: `065eb9ba371c29a2939d478e430c22b78ea36a1b`
- SHA256: `d21d46667e89f98fc6fae5f2087e22f2c9a054f23297db30f096148efe0a1af0`

Both bootstrap and driver check the original source identities. API reads stay within the selected repository, use GET, reject redirects, validate returned file metadata, and bind decoded bytes to their Git blob. Tests and coordinator subprocesses receive no GitHub token. The workflow does not change the proof checker, Lean pins, existing worker branches, or schedules.

## Requests

Commit a UTF-8 JSON request to `research/math-fleet/hosted-coordinator/request.json` on the isolated runner branch:

```json
{
  "schema_version": 1,
  "action": {
    "op": "heartbeat",
    "worker": "w02",
    "run_id": "<the live run you own>",
    "worker_generation": 7,
    "target": null
  }
}
```

Replace the sample identity and generation with your own current verified fence. A target-bearing lease additionally requires its exact target and target generation, as specified by the original coordinator.

The action uses the original coordinator schema, except that callers must omit `now`. The driver supplies fresh UTC time after capturing CONTROL. Unknown top-level fields and caller-supplied timestamps are rejected. Do not put credentials, service lease tokens, private account identifiers, or unrelated material in a request.

The committed initial request is a **smoke test**. It asks the original planner what an acquisition would do while w01 is occupied. Its receipt must never be applied. A `busy` result demonstrates the full path without creating a lease; if availability changes, even a changed proposal remains only an unapplied plan.

Concurrent callers should create their request commits with expected-head protection. Each run reads its own event commit. No workflow run writes the request or CONTROL, and running or queued work is not cancelled by a later request.

## Execution and receipt

The driver reads the control branch head, then fetches exact CONTROL bytes at that immutable head. It calls the pinned program twice using Python isolation and argument arrays:

1. `plan`, against the captured raw bytes, Git blob, branch head, and fresh action.
2. `verify-proposal`, against the same snapshot and the complete generated proposal.

A failed source check, request check, original planner operation, or proposal verification fails the job. The driver returns the raw request, raw coordinator source, raw CONTROL, their immutable identities, the exact action, original proposal, verification output, and timestamps in a complete receipt. The receipt always states `remote_write_performed: false`.

The receipt is printed as numbered JSON chunks in the job log, with a chunk count and SHA256. A connector-only caller can fetch the decoded job log and reconstruct the receipt in memory; no ZIP extraction or local filesystem is required. Preserve exact text when joining chunks, and verify the complete receipt digest before parsing or using it. Verify the receipt's event commit and source identities against the reviewed workflow run.

## Reading a receipt without a shell

`read_receipt.js` installs `MathFleetReceiptReader` and uses the existing pinned worker adapter only for its reviewed JSON, hashing, and timestamp utilities. Load that adapter according to its [immutable-source guide](https://github.com/tharunekam/open-math-agents/blob/research/math-fleet-control/research/math-fleet/tools/COORDINATOR_WORKER.md), then evaluate the reader from the exact reviewed runner commit.

```javascript
const decoded = MathFleetReceiptReader.decode(
  authenticatedJobLog,
  {
    now: currentUtcFromClock,
    expected: {
      request: {
        commit: observedWorkflowEventCommit,
        sha256: independentlyFetchedRequestHash
      }
    }
  },
  MathFleetWorkerCoordinator
);
```

The reader checks sequence completeness, duplicate/mixed frames, exact UTF-8 length, the receipt digest, embedded file hashes, fixed source identities, original verifier success, and internal receipt relationships. Supplying `now` additionally requires all receipt times to fall within the 60-second window. Omit `now` only for historical inspection; the result then reports `freshness_verified: false`.

The returned flags always preserve `remote_write_performed: false` and `requires_remote_cas_and_readback: true`. A decoded receipt does not authenticate a log from an arbitrary source: obtain it through the GitHub connector for the exact successful reviewed workflow run, bind the event/request identities, and follow the application procedure below.

## Applying an eligible proposal

A successful job is **not** an ownership transition or proof acceptance. Apply only a request you are actually authorized to carry out. Existing operating-protocol admission, worker ownership, exact-target availability, independent review, and publication requirements still apply.

Before any write:

1. Require a successful run for the exact reviewed workflow/request commit. Reconstruct and verify the complete receipt and source hashes. Check that the original verification output says the proposal is valid for its snapshot.
2. Read current UTC time. Reject a future-dated plan, or one more than **60 seconds** old measured from the injected `action.now`. Original `verify-proposal` replays the recorded timestamp; it does not itself check the current wall clock.
3. Fetch the live control ref and CONTROL at that exact head. Verify its tree entry is a regular file with mode `100644` and the expected blob; a dereferenced Contents API response alone is insufficient to establish file mode. Require the same head, exact raw bytes, blob, revision, and state digest as `proposal.requires`. Recheck the live worker/target generations and real-time lease expiry. A queued run or successful stale plan does not preserve an expired lease.
4. If `result.changed` is false, perform no mutation. Otherwise use the captured commit's **base tree** and change exactly one regular-file entry: mode `100644`, path `research/math-fleet/CONTROL.json`, content equal to the exact `proposed_content`. Preserve every other tree entry, then create a commit whose parent is the captured head.
5. Immediately before moving the ref, repeat the 60-second age and real-time lease-expiry checks; staging a tree and commit does not stop the clock. Move `research/math-fleet-control` with `expected_sha` equal to that captured head and `force=false`. Read back the ref, exact CONTROL bytes/blob, revision, and relevant ownership fences before acting.
6. On a conflicting head, expired freshness window, or uncertain response, do not reuse the stale proposal. Reconcile the live result and request a fresh plan if needed. Never force-push or overwrite another worker's update.

The runner deliberately has no automatic apply mode. It also does not relax the original coordinator's repository-specific publication rules. Historical references in that program do not authorize operations outside the current project boundary.

## Validation

The workflow runs the adapter tests before every live plan. Tests use the same pinned original coordinator on synthetic control states, with the GitHub token removed and no network required. The Python suite exercises byte integrity, action validation, fresh timestamps, original acquisition/take/busy behavior, generation/shard rejection, and lossless receipt transport. The JavaScript suite exercises complete and malformed receipts, Unicode, provenance, internal crossbindings, and freshness boundaries. Each workflow also passes the real freshly generated Python receipt through the JavaScript reader, requiring exact request identity and verified freshness.

The original coordinator source and existing proof-verification pipeline are unchanged. A hosted plan verifies coordination logic only; Lean acceptance still requires the exact proof, statement guard, allowed-axiom audit, and actual checker verdict.

See the [coordination interface](https://github.com/tharunekam/open-math-agents/blob/95e0cd5dde9320d65cb3f833b3f76531f3d1c4ff/research/math-fleet/tools/COORDINATION.md), [operating protocol](https://github.com/tharunekam/open-math-agents/blob/research/math-fleet-control/research/math-fleet/docs/OPERATING_PROTOCOL.md), and [current project scope](https://github.com/tharunekam/open-math-agents/blob/research/math-fleet-control/research/math-fleet/docs/CURRENT_USER_SCOPE.md) on the control branch for the controlling rules.
