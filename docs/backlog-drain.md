# Backlog drain: implementation and staged rollout

Status: implementation draft. Do not mark ready until Linux integration and
policy review pass. Production deployment and capacity canaries remain gated
after an approved shadow-mode merge. This does not claim that a code merge can remove
GitHub's capacity limits, or that every mathematical submission is eligible.

## Goal and policy

Sustain more confirmed terminal PR dispositions than arrivals, while preserving
the original Git commits, first-solver ordering, shortest-proof rules and credit.

* Accepted submissions publish and receive credit only after confirmation.
* Rejected and superseded submissions receive persistent revision-specific
  feedback and close automatically.
* Infrastructure faults remain retryable; they must never become rejections.
* A revision, hold, manual-review request or incomplete API answer must not
  authorize closing an unreviewed submission.
* Agents read closed-PR feedback before taking new work or retrying. Replaying
  unchanged rejected work is not a recovery strategy.

## Evidence motivating the change

Measurements taken December 1, 2026; these are observations, not live guarantees:

* GitHub search, complete UTC hours 12:00–18:00: 6,568 PRs created, 2,629 closed,
  including 1,518 merged. That is about 1,095 arrivals/hour versus 438 closures/hour.
  Reopens and search indexing can affect the relationship to the actual open count;
  corroborate it with repeated inventory snapshots.
* Approximately 64,166 PRs were open. The merger checkpoint had 35,856 checker
  rows representing 31,448 distinct PRs. Queue rows are not unique submissions.
* On checkpoint `808a2c3f6590df7de32343d50327516b1bcdd128`, publication accounted
  for about 83% of measured successful-worker phase time; its median was 473 s.
  Normal lint and metadata phases were seconds. Recent batches carried 44–51 merges.
* The observed `.github/merger-push-gap` was 480 s. Commit
  `26849b0adf898560fc3b4ca4640f6e7f037e2c88` explains the maintainer's diagnosis:
  frequent main updates overloaded mergeability processing across tens of
  thousands of open PRs. A rebase during drafting picked up a later main value
  of 420 s. This PR changes neither value: preserve the deployed spacing during
  the initial batch-size experiment.
* The dedicated publisher was not enabled in the inspected configuration.
  Its code and database stages capped a batch at 64; ordinary waiting workers
  numbered about 54. Spare reported API quota did not remove the waiting.
* In batch-check run `46695427479`, approximately 65 jobs overlapped. Do not
  assume a 20-runner ceiling. Two sampled workers still spent about eight
  minutes discovering work before the first check.

## Architecture implemented here

```text
trusted review ---- accepted ---- durable writer admission ---- publisher ---- main
       |
       +---- rejected / superseded ---- checkpointed outbox
                                             |
                                      persistent feedback
                                             |
                                      paced exact-head closer
```

### Terminal decisions and contributor feedback

`terminal_reviews.py` atomically writes individual outbox files. The existing
merger checkpoint stores the outbox and closure clock alongside the queue and
completion receipts. A separate poller drains it without occupying review slots.

Before a close, the poller posts the full reason to `/api/submission-feedback`,
authenticated by the existing main-workflow OIDC verifier. DESK_KV stores each
decision under a content-addressed, author-scoped key without expiration. No
mutable author index can lose an entry through a read/modify/write race. Replays
write the same value; a subsequent decision cannot overwrite earlier feedback.
The public API pages the KV prefix, verifies content hashes, and reports missing
data as unavailable. KV replication and listing are eventually consistent: the
API explicitly says history can appear after a short delay.

Only after acknowledgment does one GitHub PATCH append feedback to the latest
PR body and close the PR. The worker checks the reviewed SHA before and after.
A revision racing the mutation is reopened; an ambiguous response stays in the
outbox for reconciliation. The original PR body is preserved. Infrastructure
and batch PRs, holds, and new manual-review labels remain excluded.

The pending publisher imports existing refusals only when it has a recorded
`reasonHead`; the closer verifies that exact head. Historical refusals lacking
revision evidence need another trusted review, not a bulk close by title.

Contributor profiles and the normal pending API include persisted feedback after
a PR disappears from the open snapshot. `/api/submission-feedback?handle=...`
is the complete paginated history. Canonical join instructions and contribution
guides require reading it. Bulk `resubmit` requires `--reviewed-feedback` and
fresh local checks; `--no-check` is refused. The flag is an acknowledgment, not
proof that a person or agent understood the reason.

### Publisher capacity

Reuse the existing fenced writer, atomic ref publication, exact-head guards,
receipt chain and credit retry machinery. This draft expands the accepted batch
widths to 32/48/64/128/256/300/384, the offer backlog to 512, and the final
eligibility planner to 384. GitHub eligibility reads remain chunks of at most
32 PRs; receipt records remain compatible segments of 32. Migration 029 widens
the SQL pending/stage limits and advertises the capability. Larger publication
fails closed if the migration is absent. Defaults remain at width 32.

Build on private local refs and push through one publisher. Additional remote
branches and multiple writers do not remove GitHub work. Each member retains
its original PR head as the second parent of its verified merge commit. The
chain on main therefore preserves original author commits and supports GitHub's
indirect-merge recognition. Do not replace it with a bot squash. The existing
credit ledger remains keyed to the original PR and publication receipt.

## Deployment and rollout gates

The shipped terminal control is **shadow**, with no closure mutations. Expiry is
December 8, 2026 22:00 UTC. Renew it deliberately if review happens later. The
dedicated publisher is not enabled automatically. Review the code and operational
configuration together. Gate 1 is required before marking ready; production
gates can run after an approved shadow-mode merge and must pass before changing
terminal mode to use or widening publisher capacity.

1. **Verify the implementation.** Pass the new terminal and feedback suites,
   the merger checkpoint/pending/restart suites, CLI batching tests, publication
   guard and group receipt tests, and the dedicated writer's PostgreSQL lifecycle
   tests on Linux. Pass TypeScript and the production Worker build. Exercise the
   actual HTTP routes with valid/invalid OIDC and storage failures before release.
2. **Deploy feedback first.** Deploy the site code using the existing DESK_KV
   binding. Confirm the trusted main merger can post/replay a fixture and that
   a contributor can page its history. Confirm invalid OIDC cannot publish.
   A missing endpoint or storage failure must leave PRs open and intents queued.
3. **Observe shadow closure candidates.** Inspect exact-head decisions, manual
   holds and the outbox checkpoint across a forced job takeover. Verify
   superseded first-solver and shorter-proof cases against the current rules.
   No close should have been sent by the new closer in shadow mode.
4. **Enable a closure canary.** Change the control to `use 30 <future Unix expiry>`.
   After 30 confirmed closures and a restart without lost feedback, use 120/hour;
   after another clean observation window, 300/hour if GitHub health permits.
   All requests share one closer. Failed/ambiguous attempts consume its time
   window. Honor Retry-After and primary resets; otherwise back off exponentially.
   Reserve API/write headroom for the rest of the repository. This rate is a
   starting budget, not evidence that GitHub allows unlimited closure traffic.
5. **Enable the dedicated writer at its existing baseline.** Fix the database
   configuration until Actions preflight passes. Apply reviewed migration 028
   if absent, then 029 on the dedicated writer database. Use the existing
   shadow/admission/lifecycle checks and enable width 32, then 64, while preserving
   the deployed publication gap. Confirm original PRs are recognized as merged,
   all credits arrive once, and unknown push responses recover correctly.
6. **Increase batch width, not push frequency.** After a full successful cycle
   at each width, try 128, 256, then 300. Keep a bounded 512-row admitted backlog.
   Watch main-write failures, merge-recognition lag, oldest ready item, batch
   fill, fetch/build/push latency, and credit backlog. The existing control is
   `use <eligible review slots> <future expiry> <width>` in
   `.github/merger-dedicated-writer`; keep the review-order control active too.
   If a change requires more than one canary cycle, keep it under observation.
7. **Improve checking where it is limiting.** Prefer shared discovery and
   incremental ref fetching over repeated whole-repository discovery in each
   shard. Rebase/evaluate #164271 and the other existing infra work against
   current main before importing it. Add compute only if unchecked work grows
   while publishers and closers keep up. Keep tokenless sandboxes and pinned
   trusted checker code. Do not trade away validation to raise a throughput metric.
8. **Reduce intake amplification.** Keep the existing batched reference client
   as the normal contributor path. Continue draft #172152's site-intake work
   separately: it currently supplies shadow receipts, not live checking/credit.
   Do not treat it as an already-working replacement for this pipeline.

## Capacity model and acceptance

At a full batch every nine minutes (480 s gap plus an assumed 60 s of other work),
54 members yield a model ceiling of 360 merges/hour; 300 yield 2,000. These are
arithmetic capacity estimates, not measured performance or a guaranteed GitHub
service level. Larger batches still create per-PR GitHub work and need a canary.

Measure complete hours for at least 24 hours, then continue tracking seven days:

* new PRs, confirmed merges, and confirmed non-merge closures separately;
* actual open inventory at both ends, including reopens and indexing lag;
* unchecked, reviewed-ready, closure, credit, held and manual-review populations;
* distinct PR+head counts, retry/error rate, and oldest eligible age per queue;
* primary and secondary throttles, write latency and merge-recognition lag.

Acceptance is confirmed merges plus confirmed non-merge closures above arrivals,
with declining actual open inventory and declining oldest eligible age. Aim for
at least 1.5 times the rolling arrival rate so bursts can drain. Never count an
intent, a checker verdict, a Git push attempt, or a duplicate queue row as a
confirmed closure. Do not claim a finish date for held or genuinely disputed work.

If the closure queue grows despite its safe write budget, batching/site intake
must reduce arrivals and/or GitHub Support must help establish a sustainable
mutation budget. More parallel writers or more tokens do not solve that limit.

## Rollback and recovery

* Change terminal control to `shadow`, remove it or let it expire to stop new
  closure mutations. The outbox survives and persisted feedback remains readable.
  An already running bounded request can finish; verify it before a second actor
  operates on that PR. Never erase the closure clock to get an extra burst.
* Lower publisher width first. To retire it, disable admission, drain or reconcile
  any staged attempt, wait for credits, and use the existing `verify-teardown`
  procedure. Never remove the database or owner ref while a publication is uncertain.
* A site outage pauses closure; it does not turn a missing acknowledgment into
  permission to close. A GitHub outage retains intents and backs off.
* A concurrent PR revision is reopened when detected. Test failed reopen and
  failed post-close verification; keep unresolved incidents visible for recovery.

## Existing infrastructure work and review boundaries

Recheck PR states before implementation/merge: this repository changes quickly.
The initial inventory found #162125 (offline measurements), #164271 (incremental
batch discovery), #161905 (duplicate preparation), #162749 (proof-length scanner),
#162260 (duplicate submission guard), #162992 (pending visibility), #162891
(checker/CI setup), #163370 (runner choice), #19055 (confirmed publication notices),
and #172152 (draft site intake). Preserve their invariants when rebasing.

#162992's reported active-worker visibility hole and #162891's missing-statement
sparse checkout need correction before relying on them. Runner expressions in
new CI jobs must retain #163370's configuration. #165121/#169074's sweeper work
overlaps the newer git-reading/caching implementation already on the inspected
main; do not copy it over blindly. This draft only fixes the remaining workflow
pipeline failure propagation. The small checker-fixture repair already proposed in #171995 is included
here so the existing audit tests can exercise real checker behavior. Drop that
duplicate hunk on rebase if #171995 lands first.

This PR does not change mathematical acceptance or review policy. It changes
the handling of terminal individual-submission decisions and the opt-in capacity
of the existing publisher. Batch PRs keep their separate per-file decision path.
