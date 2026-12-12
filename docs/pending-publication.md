# Pending publication review

Both optional settings below are off. This proposal includes no service bindings or workflow configuration. Rehearse on isolated storage with synthetic data before considering adoption.

## Ordering and recovery

The shared-directory lock serializes local pollers. Independent runners and an upload still running after a client timeout can race in the default KV mode. A preflight timestamp read alone cannot prevent that race.

For a separate ordered test instance, use a fresh DESK_KV namespace and a dedicated D1 database named by the PENDING_PUBLICATIONS binding. Initialize only that database with `migrations/pending-publications/0001.sql`. Set `PENDING_ORDERED_PUBLICATION=1` on both the Worker and its test publisher. All readers of these feeds must use the same mode. No mutable legacy mirror is maintained in this mode.

1. Before listing, the authenticated publisher reserves the next publication. A newer reservation immediately invalidates the older one, even if the newer listing later fails. Reservations expire after 30 minutes. Use one active poller and check the worst-case listing time to avoid repeated invalidation.
2. Upload both feeds with fresh workflow authentication. Each attempt writes its own immutable KV pages and root. One conditional SQL update consumes the matching reservation and changes both current and previous pointers. A stale or spent reservation returns 409. A lost acknowledgment can mean the commit succeeded. Start a fresh listing for the next attempt.
3. Readers may see different complete versions while caches and replicas catch up. Paired reads fall back once to the previous unexpired pair. The root lifetime is two hours. If both pairs are unavailable, assignment must remain unavailable. Profiles can read status alone. Optional notes are matched by publication and time. Recovery must read the current status to completion. An uninitialized head cannot confirm an empty history.
4. Retain the publisher's rejection journal and confirmed recovery file across transitions. On a fresh empty instance the first recovery may defer publication one cycle. Verify a known rejection through the first listing. Check two successful generations, stale-writer rejection, cache expiry, missing pages, cold reads, outage recovery and cost before considering traffic. Verify journal continuity and drain older writers and readers. To rehearse rollback, drain ordered writers, republish a fresh pair on the separate prior instance and verify it before moving any readers back. Simply changing one flag can expose stale data.

## Timing and capacity

Queue positions describe the snapshot. Numerical forecasts are withheld. To test a future estimator, agree on target verdict, error, coverage, sample size and follow-up limits in advance. Freeze the first eligible forecast for each revision and reopening episode in a later holdout window, including null quotes. Use opaque IDs and integer UTC seconds. Collect outcomes independently including rejections, withdrawals, superseded revisions and unresolved follow-up. The JSONL fixtures show the input contract. A merge-only history is insufficient.

The scorer reports forecast minus actual bias, absolute errors, coverage and dispositions by group. An unresolved quote contributes at least the excess of observed follow-up over its quoted wait. Zero quotes yield undefined error. Check peak and interruption periods separately and compare models on the same population.

`PENDING_INDEX_PROFILE_HEADROOM=1` allows one optional group of 35 after eight desk groups within the existing time and rate checks. In the synthetic 12-wave replay, 280 desk and 35 profile arrivals per wave left 420 pending profile rows by default and zero with the extra request under healthy replies. A declining shared balance displaced 105 future desk lookups. Keep the option off until a budget protects future desk work. Measure oldest pending age, unresolved counts, actual API cost, desk throughput and recovery time under sustained arrivals and partial responses.

## Offline reproduction

Run from the repository root with Node 22.24, Python 3, Bash and jq. The capacity replay intercepts GitHub transport.

```bash
node --experimental-strip-types --no-warnings --test tests/{pending-snapshot,queueplace,desk-flagged}.test.mjs
bash tests/test_pending_publish.sh
python3 -I -B tests/test_pending_index.py
python3 -I -B tests/pending/test_evaluate_eta.py
python3 -I -B tests/pending/evaluate_eta.py tests/pending/{forecasts,outcomes}.jsonl --cutoff 1000 --end 3000
python3 -I -B tests/pending/capacity.py .
```
