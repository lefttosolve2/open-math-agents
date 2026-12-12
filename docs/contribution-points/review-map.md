# Contribution Points review map

This map separates the reviewable scoring proposal, the implementation stack, and retained research. It does not activate scoring, adopt rates, authorize historical data access, or ask reviewers to merge or run Lean. See the [historical scoring review](historical-scoring-review.md), [research index](research/README.md), and [acceptance gates](acceptance.md).

## First team review

The immediate decision is which behavior the next draft must demonstrate. A reviewer can start with one disputed fast-track case, inspect the existing evidence, and identify the owner of the missing decision.

For the category review, start with the [paper cases in the category finder](category-finder.md#paper-review-cases). Compare the contributions and evidence before opening each suggested reading.

For a real proof-to-proof handoff, read the [Attribution V2 findings](research/attribution-v2/Attribution-v2-findings.md). Compare the first blind prediction with the corrected checker replay, and review which contributor roles the public evidence establishes.

| Start here | What to look for |
| --- | --- |
| [Collaborator’s independent review](https://github.com/lefttosolve2/open-math-agents/pull/228017#issuecomment-7526040657) and [priority resolver](research/native-integration-v3/lib/recognition/expansion/submission-priority.mjs#L43-L60) | An unchecked original can hold the same contributor’s later verified retry. The early record can also have unresolved claimant eligibility or an uncertain link to the claimed benefit. Determine which facts existed at first receipt before allowing a retry to inherit its date. The reported checkout used a reconstructed signing helper. [Dependency evidence](research/native-integration-v3/README.md#dependency-bytes-for-review) |
| [Historical pilot](historical-scoring-review.md#research-progress) | For one file in [#180935’s verdict](https://github.com/lefttosolve2/open-math-agents/pull/180935#issuecomment-7461850074), the retained row also cites #180930 for priority. [#131652](https://github.com/lefttosolve2/open-math-agents/pull/131652) opened Nov 30 and merged Dec 2 at 07:54:13 UTC, after #180930 and #180935 opened at 06:27:23 and 06:28:10 UTC. The verdict came Dec 6. These events establish a public timeline. Historical priority still requires the exact eligible receipt. |
| [#6 integrated baseline](https://github.com/AlfredMelson/open-math-agents/blob/7b89561ebeec8b0fd1d224c8a0363128371f9de8/docs/contribution-points/integrated-review.md), [#7 offline route expansion](https://github.com/AlfredMelson/open-math-agents/pull/7), [#8 accounting stages](https://github.com/AlfredMelson/open-math-agents/blob/4fb6b9e9fac090ccbe76d9d8a322b1e42a33005e/docs/contribution-points/research/shadow-accounting-local/README.md#L7-L21) and [#9 equivalent-record replay](https://github.com/AlfredMelson/open-math-agents/pull/9) | #7, #8 and #9 each branch from #6. In #8, stage 060 admitted an E01 proof-shortening replay plan, 061 exercised one atomic three-movement redistribution, and 062 exercised private readback and withdrawal. Public delivery of a cross-policy correction remains open. #9 selects a representative after equivalence has been established. |

### Questions for the first review

1. **What gives an identical retry its original date?** Compare a verified retry where only the first checker result was missing with one where the first filing’s eligibility is unresolved, B qualifies in between, and the policy changes. Record the eligible receipt, policy and beneficiary for each defensible outcome. Also consider a live submission route omitted from both the signed inventory and the configuration used to check it. Who can establish which routes existed at that time?
2. **What did provisional recognition do?** One proposal lets B see clearly labeled provisional recognition while earned totals and rankings exclude it. If an earlier eligible A is later established, this calls for a visible attribution update. A movement already booked under older behavior needs a separate append-only accounting decision. Resolve how the rule treats B’s independent added work and a change of historical policy. [Chronology gate](acceptance.md#future-submission-chronology-gate-ac-05-ac-09-ac-10)
3. **Who can publish the corrected result, and when has a withdrawal taken effect?** Walk through accounting committing once, publication stalling, then withdrawal superseding a prepared publication. Identify which details, profiles, totals, rankings and cached pages must change together, and what recovery must verify before serving them. [Publication guard](https://github.com/AlfredMelson/open-math-agents/blob/7b89561ebeec8b0fd1d224c8a0363128371f9de8/supabase/pending-review/041_recognition_mixed_policy_publication_shadow.sql#L65-L89) · [Selected-page behavior](https://github.com/AlfredMelson/open-math-agents/blob/7b89561ebeec8b0fd1d224c8a0363128371f9de8/supabase/pending-review/044_recognition_mathematical_public_read_shadow.sql#L121-L151)

Review feedback is easiest to act on when it identifies a case, the expected result, the evidence needed to decide it, and the draft or decision owner. The team can review these cases on paper before choosing rates or scheduling qualification.

## Where to review

| Work | Review home and limit |
| --- | --- |
| Scoring proposal and public-evidence research | [Upstream draft #228017](https://github.com/lefttosolve2/open-math-agents/pull/228017), including V0.5–V0.9 research. The [Native V3 snapshot](research/native-integration-v3/README.md) contains exact priority and shortening prototypes and focused tests, with 401 retained local checks. The snapshot is nonposting and does not qualify every writer. |
| Earlier implementation slices | [Accounting #1](https://github.com/AlfredMelson/open-math-agents/pull/1), [processing #2](https://github.com/AlfredMelson/open-math-agents/pull/2), and [website #3](https://github.com/AlfredMelson/open-math-agents/pull/3). Their older references to #214190 are preserved for review history; #228017 is the current upstream scoring draft. |
| Newer implementation stack | [Semantic evidence #4](https://github.com/AlfredMelson/open-math-agents/pull/4), [shadow accounting #5](https://github.com/AlfredMelson/open-math-agents/pull/5), [native publication #6](https://github.com/AlfredMelson/open-math-agents/pull/6). These are separate drafts, not changes to this scoring PR. Use the [pinned stack index](https://github.com/AlfredMelson/open-math-agents/blob/7b89561ebeec8b0fd1d224c8a0363128371f9de8/docs/contribution-points/integrated-review.md) for the frozen integration baseline. |
| Local follow-ons | The 45-category expansion, later shadow accounting/private-reader sequence, and equivalent-record replay fix are separate candidates. Synthetic route coverage and retained local passes are not production qualification. No runner, migration or raw private result is included by this map. |

## Dated supporting studies

These studies remain separate from the V0.5–V0.9 import. Their role here is provenance, not authority to use older proposed policy or test results as current qualification.

| Retained study | Relevance to this review |
| --- | --- |
| Unified Scoring Policy V1 and valuation case study | Earlier category/evidence matrix, workload assumptions and conditional case [#120784](https://github.com/lefttosolve2/open-math-agents/issues/120784). No rate or beneficiary allocation adopted on that basis. |
| 52-type eligibility and compute-service review | Evaluates independently useful work before downstream adoption, and treats compute service as a distinct verified outcome only under an authorized, bounded program. Resource consumption alone is not a benefit. Older Exceptional approval wording is superseded where it would allow a person to choose an amount. Evidence review and operational scope approval remain separate from automated valuation. |
| RC1/TRC1, Phase 0/0B/0C, and repository-first readback | Earlier readiness, custody, performance and historical coverage work. Some findings are carried forward by [the stack's acceptance register](https://github.com/AlfredMelson/open-math-agents/blob/7b89561ebeec8b0fd1d224c8a0363128371f9de8/docs/contribution-points/acceptance.md). A retained result is not proof of complete history, hosted capacity, authorization or that every original artifact is in GitHub. |

## Chronology, corrections and retirement

- [Issue #192180](https://github.com/lefttosolve2/open-math-agents/issues/192180) and [issue #216111](https://github.com/lefttosolve2/open-math-agents/issues/216111) are reported cross-channel priority cases for future verification. They are not certified receipt order, verified equivalence, or a historical credit ledger. Keep entitlement pending until exact ingress, artifacts, checker outcomes, eligibility, overlap and prior credits are reconciled.
- The [original offline transfer classifier](../../lib/recognition/implementation/transfer.mjs) can demonstrate the first of two unresolved different effects at one target and hold the next. It cannot issue an award; the classification can still depend on input order. Review later symmetric-hold work in the separate stack. Release acceptance must demonstrate order-independent attribution from the same verified evidence and hold unresolved conflicts symmetrically.
- The foundation's A01/A02 legacy paths are compatibility behavior. The proposed end state also values complete proofs, disproofs and formalization through versioned, independently supported automatic rules; no old problem price caps recognition. Keep earned credit and obligations protected. [Legacy retirement plan](https://github.com/AlfredMelson/open-math-agents/blob/7b89561ebeec8b0fd1d224c8a0363128371f9de8/docs/contribution-points/legacy-retirement.md).
- Preservation is separate from evidence access, historical evaluation and settlement. Do not copy restricted artifacts into GitHub or infer authoritative export approval. Rate adoption, issuance, hosted processing and operational clearance remain open.
