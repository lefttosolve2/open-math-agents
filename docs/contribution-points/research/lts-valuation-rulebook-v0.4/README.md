# Left to Solve — Automated Mathematical Outcome Index V0.4

**7 December 2026 | Read-only research and executable local prototype | No points issued**

## Decision requested

GO for independent offline replication of the candidate index and a separately authorized, disposable Lean comparison experiment on the exact frozen sources. **NO-GO for production integration, automatic duplicate-award denial, valuation of mathematical significance, and issuance.** The 594-test accounting baseline remains separately reported and unmodified. This package has 56 new independent offline tests; do not combine the counts as one qualified suite.

The contributor-facing rule is simple: recognize a verified new mathematical effect at its published rate; preserve credit for distinct useful methods, transfers and applications; do not pay twice for the same effect and purpose; keep insufficient evidence pending. No operator selects an individual's points. No original Solution Points value caps new contributions.

## 1. What is implemented

- A Python/SQLite candidate index storing immutable declaration occurrences in a single frozen corpus. A repeat is idempotent; changed metadata for the same identity is rejected. Two covering indexes retrieve bounded source-body and optional typed-fingerprint candidates. Results distinguish a comparison candidate from no indexed hint; neither establishes novelty or equivalence.
- An offline comparison planner groups matching hints, chooses a deterministic representative, and queues canonical pairs without duplication. Jobs are pending only. It never unions mathematical identities based on source similarity. It has no publication or accounting writer.
- A small independent exact truth-table comparison engine for a bounded Boolean **test domain**, covering equivalence, directional implication, neither implication and complement detection. It checks every assignment of up to eight named atoms, limits formula size/depth and rejects unsupported inputs. This is not a Lean parser, mathematical-significance classifier, or production attestation adapter.
- A real-data replay of four retained frozen reduction files (16 hypothesis declarations), retaining the V0.3 cohort of 64 historical batch dispositions. The two retained OEIS files are hash-verified context, not additional indexed declarations. Seven historical proof paths can be linked to the four reductions by filename only. The package does not requery the site or modify the prior cohort.
- A generated Lean comparison witness file containing nine proposed `rfl` equalities and axiom-report commands. Lean was not installed in the research environment. The witness has not been executed or certified.

## 2. Source verification and actual result

Frozen repository `lefttosolve2/open-math-agents`, commit `7b89561ebeec8b0fd1d224c8a0363128371f9de8`.

| Branch | Reduction file | Git blob SHA-1 |
|---|---|---|
| A | `Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R1.H1.R3.lean` | `77c58b6f0a02fa27b2bf9a232f115c8e0813ceda` |
| B | `Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H2.R2.H3.R3.lean` | `cf59c9a014ae5b4792084766c2fbbcc64406ad49` |
| C | `Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R2.H3.R3.lean` | `0f2670234574965c506ce29b5109d523e13c945c` |
| D | `Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H2.R1.H3.R3.lean` | `e5e9567991d0918828b7aa565388f06b121d04bc` |

A/B and the OEIS statement and proof were retained from V0.3, whose SHA256SUMS verification passed. C/D were acquired via GitHub at the same frozen reference; source blob checks matched after correcting a missing pair of `open` lines in a local transcription. All six source objects match the pinned Git object IDs. The input manifest and expected paths/object IDs are independently pinned in `pilot.py`. Git object identity is source provenance, not mathematical proof authority. No repository write, live checker run, or production query was performed.

H1 (modular divisibility), H2 (3-adic valuation lower bound) and H3 (evenness and divisibility) have exactly matching proposition bodies across all four files under the restricted extraction used here. Their surrounding imports and namespaces differ. H4 has four different source bodies, which neither proves their independence nor rules out overlap.

| Measure | Result |
|---|---:|
| Actual hypothesis declarations indexed | 16 |
| Declarations with a matching source hint | 12 |
| Multi-member source hint groups | 3 |
| Declarations without an indexed hint | 4 |
| All unordered pairs within the three matching groups | 18 |
| Initial representative comparisons scheduled | 9 |
| New observations/jobs on exact replay | 0 / 0 |
| Retained batch-submission metadata | 64 |
| Exact path hints in that cohort | 7 |
| Kernel comparisons executed | 0 |
| Certified production equivalences | 0 |
| New points established / issued | 0 / 0 |

For one group of k mutually equivalent propositions, k−1 verified equality edges would be sufficient to connect all k, rather than k(k−1)/2 pairwise witnesses. The 18→9 comparison reduction is a **conditional scheduling opportunity**, not a measurement of Lean runtime. If the representative comparisons fail, the remaining pairs may require independent work; a failed witness is not evidence of mathematical difference. Do not equate group membership with a duplicate contribution.

The seven path hints belong to the same original batch (PR 180935). They include three merged kernel-accepted rows, one merged credit-pending row, two existing-proof replacement rejections, and one earlier-competing-submission rejection. These are historical disposition labels retained from V0.3, not current balances or complete authenticated verification receipts. The 16 declarations are a clustered case study, not a representative sample of the site's mathematical work. No estimate of site-wide overlap, scoring errors, savings or precision/recall is justified.

## 3. Local performance results

On the local Linux research container, the final synthetic benchmark inserted 200,000 observations (20,000 in one hot bucket, 40,000 in groups of ten, 140,000 unique). It then ran 6,000 serial lookups, 2,000 of each category, with at most eight returned candidates per lookup. Both source and typed hint lanes were enabled. The workload checked each result for the expected bound and truncation flag.

| Measure | Final run |
|---|---:|
| Build time (generation plus insertion) | 7.9838 s |
| SQLite database | 185,733,120 bytes |
| Mixed query workload elapsed | 0.5983 s |
| Median lookup | 0.097607 ms |
| p95 lookup | 0.126430 ms |
| p99 lookup | 0.194493 ms |
| Maximum lookup | 2.637785 ms |
| Maximum index result rows returned before deduplication | 20 |

The query plans use covering index searches, not full-table scans. The row bound counts rows returned by the two SQL seeks, not B-tree page visits or all physical operations. A prior run (before clarifying that metric's name) had p99 approximately 0.462 ms; the benchmark is sensitive to environment and cache effects. It deliberately omits production networking, authenticating and generating elaborated fingerprints, comparison proof generation, Lean verification, multi-process contention, fairness scheduling, durability/crash testing and live resource contention. The results are **not a production performance guarantee**. The synthetic database is temporary and not included in the archive; the small 16-record pilot database is included.

## 4. Safe integration design — keep it simple

Use the existing checked release/retained-verdict infrastructure. At the frozen reference, `tools/check.sh` performs exact target-type checking, then audits permitted axioms. `lib/recognition/implementation/repository-evidence.mjs` binds retained accepted verdicts to exact submitted/landed artifacts. These are integration points, not code modified here.

- **Fast lane:** after accepted publication, use the existing evidence and a bounded authenticated elaborated-expression export. No new proof job per submission. Generate a versioned candidate fingerprint from fully qualified constants, binder indices, explicit universe information, approved definitional normalization, exact declaration type, and pinned dependency/toolchain context. Unsupported expression forms or missing export -> unresolved. Source fingerprints remain a fallback search hint only.
- **Comparison lane:** candidate pairs run off the mathematical checker and merge critical path, under an independently bounded resource budget. First support definitional equality of exact propositions within the pinned environment. Bind results to immutable left/right artifact, declaration, environment, verification and comparison-protocol digests. A positive proof must pass the exact target and axiom audit; avoid interpreting arbitrary output or contributor-provided fingerprints as authoritative. Never infer equivalence from hash equality alone, a failed proof attempt, a timeout or missing candidate. Arbitrary logical iff between closed true propositions is not enough to establish the same independently valuable mathematical achievement. The initial proposed trust rule is specifically an audited definitional-conversion witness (verify the Eq.refl proof and exact target), not an unrestricted theorem prover.
- **Outcome identity and scoring:** only a verified mathematical relationship plus prior-work, purpose, attribution and accounting coverage may influence entitlement. Preserve declaration/derivation/usage records separately from outcome identity. Directional implication does not merge classes. Disproof, alternative techniques, transfer, formalization, and independently valuable applications retain their own verified purpose and contribution rules. Same mathematical proposition does not automatically mean same economic purpose. Unknown coverage must remain pending, never silently zero or paid. No manual valuation fallback.

The optional typed input in this local prototype is an opaque hint, not a validated Lean export. There is deliberately no method to change a comparison job from pending into certified, and no integration with the accounting ledger. The local SQLite file is not a security or authentication boundary. Before production, use a trusted adapter, authoritative versioned immutable event/receipt storage, scoped revocation and reconciliation. Use an existing supported data store if practical; the local SQLite implementation is not a requirement for new production infrastructure.

The production queue must rate-limit contributors and large hint buckets, deduplicate jobs, age and resume work deterministically, detect overflow explicitly, and reconcile snapshot coverage before any denial. The prototype returns a bounded prefix and marks truncation; it does not exhaust large buckets or claim coverage. Production comparison jobs should be admitted independently of user-facing point calculation, with an explicit pending reason while evidence is missing. Do not make mathematical checking or merging wait for the comparison queue.

## 5. Next qualification gate

1. In a disposable, authenticated frozen checker environment, reproduce the six blob checks, then build the exact four reduction modules and their import closure using the existing trusted staging path. Verify toolchain and environment identity and approved trust policy. Run `results/compare_hypotheses.lean` only inside that prepared isolated environment (`lake env lean /absolute/path/to/compare_hypotheses.lean`); the file expects the four staged `OMAReductions` modules, which a raw checkout alone may not supply. Use the existing checker guard/axiom verification or an independently qualified equivalent adapter. The file's printed axioms are for inspection, not by themselves trusted comparison receipts. Record success, failure and timeout individually; do not assume all nine will pass. This package does not execute this step.
2. Test positive and negative controls, including namespace/import collisions, alpha-renaming, differing universes, hidden hypotheses, different source hashes for the same proposition, same source hashes for different elaborated meanings, and one-way implication. Preserve alternative proofs and separate useful effects. Verify failure of an equality does not alter any contributor's credit. Test revocation and replay before using certified relations in accounting.
3. Evaluate on a predeclared, stratified, held-out cohort across mathematical topics and contribution routes. Obtain independent relationship ground truth only through bounded trusted evidence. Report recall, false positives, false negatives, unresolved rate, and candidate-to-certificate yield; a sample from one branch is insufficient. Calibrate mathematical significance and points separately against historical data, which remains outstanding.
4. Perform read-only performance qualification with real retained data, including worst-case queue/backlog, incremental restart, failure isolation and load measurements for existing checker throughput and tail latency. Require no synchronous dependency and no material degradation against a defined baseline before any deployment. A future bounded live experiment requires separate approval. No production authorization follows from this offline prototype.

## 6. Reproduction

Python 3.10+ standard library only; tested here on Python 3.13.5 / SQLite 3.46.1. No network, external database, Lean, Codex or credentials required for the offline tests.

```
python3 -B -m unittest -v test_outcome_index.py
python3 -B pilot.py --output /tmp/lts-outcome-index-fresh
python3 -B benchmark.py --records 200000 --queries 6000 --output /tmp/lts-outcome-benchmark.json
```

Use a new private output directory for the first-run census. Repeating the pilot in the same valid database adds zero new observations/jobs. The benchmark uses a fresh temporary database and removes it when finished; it needs roughly 200 MB plus temporary SQLite transaction space. Use only a disposable local output path. `SHA256SUMS.txt` protects the packaged bytes for reproducibility, not external authorization. The 56 offline tests include all 256 ordered pairs of two-atom Boolean truth tables checked against an independent bit-mask oracle; malformed/oversize inputs; candidate overflow; false/forged hints; exact replay and conflict rollback; cross-context collisions; deterministic planning; source mutation and manifest substitution; and real pilot replay. A passing test run does not establish mathematical outcome equivalence, novelty, significance, or a production scoring entitlement. The prototype does not independently replay the 64 GitHub verdict comments; their source references and retained results are included from V0.3.

**Blockers:** No Lean kernel comparison, no authenticated typed exporter or production relation adapter, no representative semantic corpus, no real production load measurement, no historical credit export, and no new scoring/accounting authority. No production changes. No points issued. No Codex involvement.
