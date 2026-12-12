# Left to Solve — Automated Valuation Rulebook V0.3

**Automated outcome identification | 7 December 2026 | Read-only research | No issuance**

## Decision requested

Continue with a small, automatic **mathematical-effect identification pilot**, not a new points writer. Separate proof acceptance, recognition of new mathematical scope, and attribution/entitlement. Retain the 52 categories and the simple V0.2 distinction between independently priced effects and cumulative measured improvements. Do not treat any original Solution Points value as a budget or cap on a problem. No operator can choose an individual award.

This iteration does not choose rates, certify the full valuation of all 52 types, or modify the 594-test accounting baseline reported in the earlier workstream. It supplies real-case triage and narrowly bounded mathematical relationship checks. All proposed eligible effects remain nonposting until their automated eligibility, valuation and accounting rules are approved and qualified. A valid but unsupported outcome remains pending, not worth zero by default.

## 1. Real repository evidence

We inspected public repository metadata and complete per-file GitHub bot verdict tables from seven batches surfaced during a bounded frozen-reference investigation. The discovery reference was `7b89561ebeec8b0fd1d224c8a0363128371f9de8`. The comments were published December 6, 2026; this is a retrospective convenience sample, **not** the requested historical Dec-4 cutoff export or an assertion of current award balances. Some verdict comment times are later than the discovery commit time. No production query, new checker run, workflow trigger, or repository write was performed.

| Batch | Files | Merged | Not merged | Source |
|---|---:|---:|---:|---|
| 177046 | 1 | 1 | 0 | [verdict](https://github.com/lefttosolve2/open-math-agents/pull/177046#issuecomment-7461885404) |
| 177010 | 8 | 2 | 6 | [verdict](https://github.com/lefttosolve2/open-math-agents/pull/177010#issuecomment-7461880432) |
| 180845 | 2 | 2 | 0 | [verdict](https://github.com/lefttosolve2/open-math-agents/pull/180845#issuecomment-7461842241) |
| 184759 | 2 | 2 | 0 | [verdict](https://github.com/lefttosolve2/open-math-agents/pull/184759#issuecomment-7461610128) |
| 180935 | 41 | 10 | 31 | [verdict](https://github.com/lefttosolve2/open-math-agents/pull/180935#issuecomment-7461850074) |
| 176582 | 6 | 3 | 3 | [verdict](https://github.com/lefttosolve2/open-math-agents/pull/176582#issuecomment-7461809160) |
| 184603 | 4 | 4 | 0 | [verdict](https://github.com/lefttosolve2/open-math-agents/pull/184603#issuecomment-7461379696) |
| **Total** | **64** | **24** | **40** | |

`cohort.tsv` retains the normalized file-level observations, with exact PR/path, verdict, reason and reported hold/length/priority details. The connected GitHub API reread all seven comments; the normalized row fingerprints match the local copy. Three path transcription errors in batch 176582 were detected and corrected by that check. The source index records comment IDs, authors, timestamps, reported landing hashes and FNV-1a fingerprints. FNV is a reproducibility check, not a cryptographic signature or proof of checker custody. A GitHub bot's report is useful evidence of historical disposition; it is not an independently validated proof term or a substitute for authenticating the exact verification and landing. The sample is clustered (41 rows from one Erdős 1052 batch); 52 paths appear to be reduction-step proofs, four root-proof paths, four reduction paths and four statements. These are path-based route hints, not mathematical classifications. The sample is not stratified across all categories, and does not support population estimates, a production acceptance rate, or calibrated fairness statistics.

### Automated triage results

| Reported disposition | Count | Correct treatment |
|---|---:|---|
| Kernel accepted, merged, no explicit hold/pending reason | 13 | Candidate for exact outcome and overlap evidence; not automatically payable |
| Kernel accepted, time hold reported | 5 | Preserve historical hold; reconcile current state separately |
| Kernel accepted, credit pending reported | 5 | Preserve pending state; do not infer missing prerequisite has since been met |
| Statement compiled; fidelity review required | 1 | Pending verified fidelity, not a mathematical result |
| Earlier competing PR or batch | 23 | Pending competition; not proof invalidity, not a permanent value rejection |
| Prior proof / failed replacement length rule | 14 | No new first-resolution entitlement established; alternative technique not evaluated by this reason |
| File submission requirement not satisfied | 3 | No accepted publication evidence; distinct mathematical value remains unknown |

The five reported pending reasons were `trusted_caller_required` (1), `step_not_registered_yet` (2), and `too_many_reductions` (2). The recorded holds were still future dates relative to the Dec-6 observations; they are not current-state assertions. Every reported prior-proof rejection agrees with the existing minimum replacement-length requirement in the comment: the new normalized character count must be at least 5% and 20 characters shorter. For example, 1308 vs 1365 is a 57-character decrease, about 4.18%, so it fails the stated percentage gate. No independently checked contribution value follows from this alone.

All 64 records were deterministically triaged. **0/64 have sufficient evidence in the retained table alone to establish a new Contribution Points entitlement.** This does not mean none of the contributors deserves points; it means no amount may be assigned from the evidence available in this bounded pilot. The prototype emits `amount_minor=null`, `earned=false`, `issuance_enabled=false` for all rows. It does not evaluate existing earned credit. There are no independent ground-truth labels of mathematical significance, so a precision/recall claim would be invalid.

## 2. Concrete cross-branch discovery — Erdős #1052

Two actual reduction artifacts at the frozen reference were retrieved and retained with matching Git blob SHA-1 object identifiers. Each defines H1–H4 under its own module namespace and import context. The first three proposition bodies are byte-identical after trimming the fixed declaration delimiters. H4 has different text.

| Hypothesis | Mathematical content (summary) | Exact body comparison | Required next proof |
|---|---|---|---|
| H1 | Modulo-three divisibility and parity | Equal | Definitional-equality witness |
| H2 | Lower bound on 3-adic valuation of product | Equal | Definitional-equality witness |
| H3 | Evenness and seed odd-part divisibility | Equal | Definitional-equality witness |
| H4 | Remaining branch-specific obligation | Different | Relationship unresolved; do not merge or declare independent |

Source A: [first reduction](https://github.com/lefttosolve2/open-math-agents/blob/7b89561ebeec8b0fd1d224c8a0363128371f9de8/reductions/Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R1.H1.R3.lean).

Source B: [second reduction](https://github.com/lefttosolve2/open-math-agents/blob/7b89561ebeec8b0fd1d224c8a0363128371f9de8/reductions/Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H2.R2.H3.R3.lean).

This is concrete evidence that path-based counting can misidentify independently new mathematical work. It also shows why merging whole reduction trees on a shared hypothesis is unsafe. Identical source text can resolve differently under imports, instances, coercions or definitions; different text can elaborate to the same proposition. The captured files have different namespaces and imports. Therefore these are **three candidate shared propositions, not three certified duplicate awards**. The first two corresponding proof files could not be fetched in this session because GitHub returned HTTP 429; no proof-term equivalence or attribution is asserted. H4 is not certified independent merely because its text differs.

`compare_hypotheses.lean` contains an unexecuted witness candidate using `rfl` for equality of the fully qualified H1, H2 and H3 propositions. Its equality types must be checked with the pinned Lean environment and permitted axiom policy; the captured source itself is not a trusted execution environment. Lean is not installed here, so no kernel checks ran. Do not copy this file into main or change the checker merely to perform this research. An ordinary Iff proof obtained by independently solving both propositions would be an unsafe semantic duplicate test: once two propositions are known true, their biconditional may be trivially derivable. Prefer definitional equality or specific independently checked structural relationship evidence; even then, prove same recognition purpose and prior coverage before treating a contribution as already recognized. Distinct mathematical techniques, applications, or efficiency improvements remain separate potential bases only when their actual incremental effect is independently established.

## 3. Two exact narrow mathematical demonstrations

### A. Shared H1: a general modular argument, not sampled numerical proof

The captured H1 has a relevant domain of p mod 3 in {1,2}, and exponent parity in {0,1}. With p mod 3 = 1, every p^e has residue 1. With p mod 3 = 2, the residue alternates 1,2. Check both bases at e=0 and the transition multiplying by p mod 3 at each parity. The two-state cycles close, so induction gives the expected residues for every natural exponent. Consequently 3 divides 1+p^e exactly for the r=2/odd cell among the claimed cells. The Python certificate verifies base, all transitions, and exact target conditions for this translated statement. It does not check the actual Lean elaboration, H2/H3, or worldwide novelty.

A small coverage fixture admits only two predeclared groups (r=1, r=2) and their union. It computes the exact set difference from the retained baseline. With the whole domain already covered, the result has no new coverage; with only r=1 hypothetically covered, the r=2 group adds coverage. An arbitrary single-cell subdivision is held. These cells and milestones are **synthetic policy fixtures** attached to the real statement, not an accepted scientific unit price or a claim that the four cases are four distinct breakthroughs. Generalized machine-generated, independently meaningful milestone admission is unresolved.

### B. OEIS A389219: respect the actual conditional theorem

The captured [statement](https://github.com/lefttosolve2/open-math-agents/blob/7b89561ebeec8b0fd1d224c8a0363128371f9de8/statements/oeis-a389219.lean) and [proof](https://github.com/lefttosolve2/open-math-agents/blob/7b89561ebeec8b0fd1d224c8a0363128371f9de8/proofs/oeis-a389219.lean) match Git blob IDs. The source proof invokes the same finite divisor-sum partition lemma twice, once for each predicate. Its exact claim is conditional, not a solution of the general odd perfect number problem.

Write S for the total divisor sum, U and Q for the two predicate-filtered sums, C and D for the complements. The partition equality follows from indicator plus its complement = 1 for every element; summing over the finite set gives U+C=S and Q+D=S. Under S>=2n and U+Q<2n, the integer affine identity

```
C+D-2n = 2(S-2n) + (2n-U-Q-1) + (U+C-S) + (Q+D-S) + 1
```

has nonnegative inequality terms, zero equality terms and a positive constant. The exact coefficient checker verifies this certificate for the translated arithmetic implication. The Euler-form hypothesis is preserved in the source and used to invoke its conditional assumption. This does not prove that the premise holds, establish any global conjecture, or prove that this translated argument is a new result. The translation itself has not received independent fidelity certification and the proof is not rechecked by Lean here. Two invocations of a common lemma do not by themselves establish two independent achievements. A distinct proved application may nevertheless add separate value if the new purpose is substantiated.

## 4. Proposed simple contributor-facing rule

**We recognize new mathematics, not new filenames.** A verified exact result, a registered meaningful advance or a separate verified use can qualify. An existing mathematical effect cannot earn another first-resolution award simply because it is presented under another path or a renamed statement. Distinct independently valuable effects are not subject to a problem-level cap.

| What the contributor sees | Automatic condition | Status |
|---|---|---|
| New result | Exact target and accepted proof, verified distinct effect, authoritative prior-state and credit coverage | Apply the published rate when approved |
| New partial progress | Certified advance within a pre-existing, objectively admitted meaningful scope | Apply published fixed or incremental rule when approved |
| Same mathematical result already established | Certified equivalent/same-purpose coverage | No duplicate first-result award; show separate contribution record and provenance |
| New use or technique | Independently verified distinct effect and source/beneficiary lineage | Apply separate rule if eligible |
| More information needed | Unverified statement relation, fidelity, prior coverage, adoption, or attribution | Pending; show exact missing fact |

This does not require contributors to know internal effect IDs or ledger mechanics. The prospective points quote must show the supported rule, condition, baseline if applicable, and amount. If the automatic rule does not exist or cannot verify the facts, do not invent an amount. Exceptional is an automatic result of a published calibrated rule when such a rule exists; no operator selects the value. No new rates are proposed in this iteration. No discretionary scoring fallback.

## 5. Proposed next small implementation: automatic comparison index

1. Reuse an accepted checker's authenticated, exact statement/type and artifact/toolchain information. Generate a versioned fingerprint from the elaborated expression with canonical binder representation and only approved definitional normalization. Include context/dependency semantics; a source text hash alone is not the final key. Store as a candidate index beside existing provenance; do not block mathematical checking or merging.
2. Compare only matching/nearby candidates in the bounded existing graph. Check definitional equality or an explicit structural equivalence/subscope witness against the exact trusted statement. Do not perform all-pairs theorem proving, rely on model similarity or compare all theorems under unrestricted proven facts. Unsupported relationships stay unresolved.
3. Preserve separate verified statement identity, mathematical effect, derivation and use edges. Reconcile only the same purpose and incremental coverage; don't equate a valid alternate proof with a duplicate contribution and don't declare different hashes distinct. Bind authentic contributor identity, canonical chronology, legacy ownership, holds and existing credit. Failed/rejected work remains attributable; negative discoveries need a separate verified effect.
4. Test this asynchronously on the two captured branch reductions, then on a stratified frozen held-out cohort with positive equality/implication witnesses and negative controls across mathematical families. Report unresolved cases, false-positive and false-negative relation classifications, cost, and correct preservation of real distinct uses. Existing checker outputs should be reused where possible. No mandatory new proof job per submission and no production writes. Exact source data and historical scoring export are necessary for entitlement and rate calibration.

The full equivalence or novelty problem is not generally decidable; there is no universal safe automatic importance oracle. Bounded supported evidence classes are the way to keep the scoring system automatic and simple while preventing fabricated confidence. Do not assign arbitrary value to hard unsolved problems or trivial statements merely because an agent creates more units. A checker certifies the exact mathematical proposition under its trust base, not scientific significance; see [Lean proof validation](https://lean-lang.org/doc/reference/latest/ValidatingProofs/).

## 6. Reproducibility and test scope

Run offline, from this extracted directory:

```
python3 -B pilot.py
python3 -B relation_pilot.py
python3 -B -m unittest -v test_pilot.py
```

These require Python 3 standard library only. The reported run passed 57/57 tests. They cover all 64 retained observations, deterministic replay under 20 shuffled orders, source census/fingerprint changes, duplicate records, attempted score injection, incorrect length/hold/priority claims, narrow mathematical certificate checks, all 81 residue-cycle combinations, six scope-order permutations, and 48 prior-subset/registered-claim combinations. Parser controls use reconstructed fixture text; the actual cohort was separately cross-checked through GitHub API rereads. Optional `python3 -B verify_comments.py --live` uses a locally authenticated `gh` CLI to perform exactly seven GET requests for the retained comment IDs and compare the normalized data and metadata. It has not been run with that CLI in this environment. No secret output is needed. The GitHub comments and their normalized fingerprints are not trusted checker attestations; source blob hashes are provenance checks, not proof validation. The Lean source captures remain unexecuted. Source credits are preserved in the exact captured files; refer to the source repository and its license for their distribution terms.

**Blockers:** This was a real metadata and source pilot, not 60 kernel-verified independent mathematical outcomes. It is not representative; 52 step-path records dominate the cohort. There is no independent ground-truth mathematical-impact label set, no end-to-end admission adapter, no calibrated valuation formula for all categories, no historical balances or attribution reconciliation, no direct kernel equivalence run, and no new accounting/production qualification. The matching H1–H3 are candidates only. Mathematical certificates apply only to the explicitly transcribed narrow contracts. Do not promote the 57 tests to a combined 651-test qualification. Historical export remains outstanding.

**No production changes. No points issued. No Codex involvement.**
