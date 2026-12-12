# Contribution Points category finder

**Proposal for team review.** What did your work let someone prove, verify, rule out or use? Identify the artifact, its scope and the best comparison you know. You can suggest several categories or leave the classification open. Useful partial work can be considered while the main problem is still open.

Different labels can describe one benefit. Record who discovered, formalized, verified, implemented or used the work. Under the proposal, a versioned rule would determine points and shares when the evidence establishes eligibility, the added benefit and the beneficiaries. A problem’s original Solution Points value does not cap distinct contributions. Existing earned credit and obligations stay protected. [Points guide](points-guide.md)

Use the examples to find a category. Each illustrates **one possible form of evidence**. A category match alone does not establish entitlement to points. The category matrix records the evidence requirements and the implementation status for each ID. The future routing proposal also includes complete proofs and formalizations. [Category matrix](../../lib/recognition/automated/category-matrix.json) · [Proposed future routes](https://github.com/AlfredMelson/open-math-agents/blob/7b89561ebeec8b0fd1d224c8a0363128371f9de8/docs/contribution-points/unified-routing.json)

- [A. Mathematical discovery and problem-solving](#a-mathematical-discovery-and-problem-solving)
- [B. Mathematical architecture and preparation](#b-mathematical-architecture-and-preparation)
- [C. Research and knowledge discovery](#c-research-and-knowledge-discovery)
- [D. Verification and mathematical integrity](#d-verification-and-mathematical-integrity)
- [E. Proof improvement and computational efficiency](#e-proof-improvement-and-computational-efficiency)
- [F. Project stewardship and other contributions](#f-project-stewardship-and-other-contributions)
- [Paper review cases](#paper-review-cases)

## A. Mathematical discovery and problem-solving

| Category | What the contributor did and evidence they could show | Where the boundary matters |
| --- | --- | --- |
| **A01** Complete proof or disproof | Provide an accepted, verified proof or disproof of the exact registered target. A verified counterexample refutes the universal claim in the registered problem. | A08 refutes an intermediate claim. A10 needs an additional method or capability when the target is already settled. The current matrix routes eligible complete results to Solution Points. |
| **A02** Formalization of known mathematical theorem | Turn a known theorem into a faithful, usable formal proof. A cited paper proof is formalized with its hypotheses intact and checked against the source. | B01 supplies a statement. C04 locates an existing proof. Retain the original author and the formalizer. The current matrix routes eligible formalizations to legacy proof credit. |
| **A03** Important partial theorem or breakthrough | Prove a new part of an open target and identify what remains. A theorem proves the forward direction of an open equivalence. The reverse direction remains open. | A06 covers a restricted domain. A04 supplies a reusable lemma. One result can fit several descriptions. |
| **A04** Nontrivial intermediate lemma | Prove a lemma that makes a specific mathematical task possible. A checked lemma removes the same side condition from two representative arguments while the target remains open. | B04 identifies the missing lemma. A04 provides its proof. A later citation may corroborate usefulness. |
| **A05** Proof of registered reduction step | Discharge an identified step in an existing registered reduction. The verified result matches the exact hypothesis and version recorded for step H2. | B02 establishes the reduction. Reconcile existing step credit, shares and obligations. Additional recognition would require a separately evidenced benefit beyond that step. |
| **A06** Verified useful special case | Settle a useful, previously open special case of a target. A proof covers every tree of bounded degree in a graph conjecture. The general graph case stays open. | A03 is broader partial progress. A11 extends a known domain. Record which cases were previously covered. |
| **A07** Improved bound or strengthened result | Strengthen a result while keeping the comparison meaningful. An upper bound improves from 12 to 9 for the same graph class, assumptions and definition of the quantity. | A11 extends the domain. A smaller number on a narrower class needs a new comparison. |
| **A08** Counterexample to intermediate claim | Refute a precise intermediate claim with a checked counterexample. A small graph violates the proposed inductive lemma. The original conjecture can still hold. | A01 refutes the registered target. D06 can establish a flaw in reasoning without refuting the claim. |
| **A09** Useful equivalence or transformation | Show that a useful transformation or equivalence preserves the required result. A reversible mapping lets a verified solver for one formulation handle a previously unsupported formulation. | B02 can require only one implication. Claim equivalence only for the directions actually established. |
| **A10** Independent proof via a new technique | Supply a different proof method that adds a verified capability. A constructive proof of a known existence theorem yields a witness for a class of instances. | A01 already covers settlement. E01 covers useful shortening. Identify the additional capability of the method. |
| **A11** Generalization | Extend a theorem to additional admissible cases and document the disposition of any equivalent existing result. A theorem for bipartite graphs is proved for all graphs in a specified larger class, including a new example. | A07 strengthens a conclusion on a comparable domain. Exhibit an instance outside the old domain. |

## B. Mathematical architecture and preparation

| Category | What the contributor did and evidence they could show | Where the boundary matters |
| --- | --- | --- |
| **B01** Faithful new formal statement | Write an accepted formal statement that matches its source. The accepted statement encodes the original quantifiers and boundary conditions, with a source mapping. | A02 includes a proof of a known theorem. D07 repairs an existing formalization. |
| **B02** Sound reduction | Establish a useful implication from named subproblems to the target. A checked derivation shows that solutions to two open subproblems would establish the root claim. | A05 discharges a registered step. B06 assembles completed parts. Record which premises remain open. |
| **B03** Adopted research plan | Give a research plan whose adoption changes how the work proceeds. A dated dependency plan leads another group to drop a redundant branch and pursue a different step. | B05 can establish a strategy’s comparative advantage without adoption. Record who acted on the plan and how. |
| **B04** Identification of critical missing lemmas | Identify a missing lemma and show exactly which obstacle it would remove. A contributor isolates a missing bound and checks that assuming it closes a stalled proof step. | A04 proves the lemma. A generic request for a better bound leaves the obstacle unidentified. |
| **B05** Better mathematical strategy | Demonstrate that a different strategy opens a better path. A representative instance shows that a new argument removes the side condition that blocked the previous approach. | The [draft matrix](../../lib/recognition/automated/category-matrix.json#L373-L379) allows a verified comparative advantage to be considered before adoption. The [retained B05 reference](https://github.com/AlfredMelson/open-math-agents/blob/7b89561ebeec8b0fd1d224c8a0363128371f9de8/lib/recognition/policy/category-reference.json#L90-L92) asks for adoption and a resulting advance. B03 depends on an actual change in plan. A10 concerns a verified alternative proof. |
| **B06** Integration or proof-assembly work | Make existing proof components work together through a distinctly attributable, accepted integration. An adapter reconciles incompatible assumptions in two checked components, yielding an accepted assembly. | A01 may describe the completion. Ordinary reuse of both parts alone supplies no separate assembly benefit. |
| **B07** Reusable definitions and formal interfaces | Create a formal definition or interface that serves a demonstrated use. Two representative constructions can now share one checked interface while retaining their intended meanings. | F06 covers a broader tool or dataset. E06 needs actual cross-target adoption and outcomes. |

## C. Research and knowledge discovery

| Category | What the contributor did and evidence they could show | Where the boundary matters |
| --- | --- | --- |
| **C01** Discovery that a problem was already solved | Establish through a documented, authorized finding that an earlier result settles the exact target. A dated theorem and a checked mapping cover every case of the registered claim, including edge conditions. | D02 can complete a scoped search without finding an earlier solution. C02 may settle only a step. |
| **C02** Identification of applicable published theorem | Show precisely how a published theorem applies to a target. A contributor matches a theorem’s hypotheses to a project lemma and demonstrates the resulting implication. | C03 may identify the formal declaration. C07 may describe the handoff. Compare the resulting benefit once. |
| **C03** Identification of applicable Mathlib lemma | Find a Mathlib declaration that discharges a particular obligation. A pinned declaration and a checked instantiation resolve the missing bound under the actual assumptions. | C02 refers to the published mathematics. Preserve citation and finder roles when the same application fits both. |
| **C04** Discovery of reusable existing formal proof | Find an existing formal proof that can be reused lawfully for a project result. A contributor locates a licensed proof and independently demonstrates its applicability in the target context. | A02 creates a formalization. Preserve the existing proof author and identify the new reuse contribution. |
| **C05** Extraction of technique from research paper | Extract a transferable method from a research paper. A worked translation of a paper’s argument reproduces its crucial step under a second, specified set of assumptions. | C02 applies a theorem directly. F04 explains mathematics. Demonstrate the method that became usable. |
| **C06** Useful negative result or dead end | Rule out a precise, relevant approach or search space. A reproducible, exhaustive enumeration excludes every candidate in a finite domain under recorded assumptions. | An unfinished search leaves the remaining cases open. D08 concerns a verifier failure. |
| **C07** Research synthesis or handoff | Synthesize or hand off research that makes a usable next step available. A dated handoff connects two results and supplies a checked substitution that resolves a documented blocker. | C02 can describe the same transfer. The narrow local example requires subsequent use. How to establish a handoff’s standalone value remains open for review. |
| **C08** Related results that advance the work | Connect a related result to a named target and show what it enables. A result for a neighboring object establishes a dependency the team can now use on the target. | C01 settles the same claim. A bibliography alone leaves the advance unspecified. |

## D. Verification and mathematical integrity

| Category | What the contributor did and evidence they could show | Where the boundary matters |
| --- | --- | --- |
| **D01** Statement fidelity check | Document an authorized finding on whether a formal statement faithfully captures its source. A line-by-line comparison verifies the order of quantifiers for a disputed statement and resolves the scope question. | D05 diagnoses a material mismatch. D07 is an accepted repair. Record the conclusion of the check. |
| **D02** Novelty check | Document a scoped novelty search and its accepted effect on confidence in a claim or its recorded status. An attributable search across named catalogues, aliases and a date cutoff changes the recorded confidence in novelty. | C01 needs a verified earlier solution. An empty search result is bounded by the corpus checked. |
| **D03** Independent confirmation | Independently verify something that materially changes confidence in a result. A second team rederives a disputed implication using an independent method and resolves a specific uncertainty. | A10 needs a useful new proof method. Repeating the same automated check alone gives little evidence of independence. |
| **D04** Upheld objection or correction | Raise an objection that is upheld and changes a recorded decision. A supported objection changes the accepted scope of a result, with both decisions and the reason preserved. | D05 or D06 may supply the underlying evidence. Record any separately established effect of the decision. |
| **D05** Identification of misstated problem | Identify a consequential mismatch in a problem statement and obtain independent confirmation of the finding. A source theorem requires strict inequality. The posted statement includes equality, where it fails. | D07 covers the accepted repair. Preserve the discoverer’s role even when someone else writes the fix. |
| **D06** Identification of proof loophole or invalid claim | Identify and substantiate a flaw in a proof or a specific claim. A proposed argument uses an induction hypothesis outside its permitted range. An independent check confirms the gap. | A08 needs a witness against an intermediate claim. A faulty proof can leave the theorem open. |
| **D07** Corrected formalization | Restore the intended mathematics in an accepted formalization. A verified replacement restores a missing hypothesis and matches the authoritative source. | D05 locates the mismatch. Distinguish diagnosis and repair while checking whether they deliver one or two benefits. |
| **D08** Reproduction of material verification failure | Independently reproduce a material failure in verification. A second environment reproduces the same material verifier failure on the same recorded input and version. | C06 needs a mathematical exclusion. D09 requires a resolution. One unexplained timeout supplies neither. |
| **D09** Resolution of checker discrepancy | Resolve a material disagreement between verification results. A version-pinned comparison explains divergent verdicts. The correction restores agreement under the intended checks. | D08 reproduces the failure. E05 improves robustness. Preserve assurance when comparing outcomes. |
| **D10** Systemic integrity issue | Establish a repeatable integrity problem affecting multiple records or decisions. An authorized audit confirms a reconciliation defect affects a defined class of records and records the disposition. | F08 can describe the same report. Document systemic scope and handle sensitive evidence through authorized channels. |

## E. Proof improvement and computational efficiency

| Category | What the contributor did and evidence they could show | Where the boundary matters |
| --- | --- | --- |
| **E01** Meaningfully shorter proof | Provide an accepted shorter proof that preserves the required behavior and has a demonstrated practical benefit. A checked replacement is shorter than the best comparable accepted version and still exports required lemmas. | E02 needs measured runtime savings. Moving work into an uncounted dependency can erase the apparent gain. |
| **E02** Faster checking/elaboration | Make checking faster on a comparable workload with equivalent assurance. Repeated paired runs on the same inputs show lower CPU time for checking under matched toolchain and resource conditions. | F07 may describe a queue-wide change. Distinguish CPU spent checking from time spent waiting in a queue. |
| **E03** Reduced memory usage | Reduce memory use in a way that matters for the workload. Repeated measurements show a proof now fits a documented memory budget while preserving the previous checks. | E02 concerns time. A lower peak on a smaller input does not establish a saving on the original workload. |
| **E04** Removal of unnecessary imports/dependencies | Remove unnecessary dependencies while preserving behavior and demonstrating a benefit. An accepted change removes an unused dependency and reproducibly reduces the build work for affected consumers. | E01 measures proof length. An import count alone says little about the downstream benefit. |
| **E05** More robust proof under supported toolchain | Make a proof reliable across specified supported conditions. A perturbation that previously broke the proof now passes across the supported versions with the same guarantees. | D09 resolves a disagreement between checkers. Record the supported environments and failures that disappeared. |
| **E06** Reusable technique or tooling adopted across targets | Demonstrate additional outcomes from a technique or tool adopted across targets. Independent teams use the tool on two distinct targets and establish what each use newly enabled. | F06 can describe a tool’s independently demonstrated capability before adoption. Check what each additional target gained and account for overlap. |

## F. Project stewardship and other contributions

| Category | What the contributor did and evidence they could show | Where the boundary matters |
| --- | --- | --- |
| **F01** Valuable new problem proposal | Propose a well-posed, valuable new problem under the published terms of an authorized programme. A submission meets a published call’s scope, has a well-posed statement and clears a bounded novelty check. | B01 formalizes a statement. D02 checks novelty. Preserve any independently supplied work on these steps. |
| **F02** Duplicate or incorrect catalogue entry | Make a verified, accepted correction to a duplicate or incorrect catalogue entry. An accepted repair links two proven-equivalent entries, keeps their old identifiers and resolves the duplicate listing. | C01 establishes an earlier solution. F03 handles metadata repairs. Preserve the different roles. |
| **F03** Catalogue references/metadata repair | Repair catalogue references or metadata that obstruct a real task. An accepted correction replaces a misdirected citation with the authoritative reference and restores traceability. | F02 concerns entry identity. F09 requires a distinct usability or reproducibility outcome. |
| **F04** Mathematical exposition or write-up | Provide a faithful mathematical explanation accepted as usable, with independently verified benefit for its intended audience. A faithful exposition enables independent readers to carry out a previously misunderstood derivation. | F09 concerns access or reproducing a task. Record the audience, task and change that was demonstrated. |
| **F05** Substantive correction of write-up | Correct an error in a write-up that materially affects its use. An accepted erratum fixes an erroneous sign and readers can reproduce the intended derivation. | D07 changes the formal mathematics. F04 may describe a broader teaching contribution. |
| **F06** Mathematical tooling or reusable datasets | Create a reusable mathematical tool or dataset with a verified capability. A lawful, versioned dataset lets another reviewer reproduce a relevant benchmark on held-out examples. | E06 requires actual additional outcomes on distinct targets. Tool creation can stand before that occurs. |
| **F07** Checker, queue and infrastructure improvements | Demonstrate an operational improvement on a representative workload and obtain the required confirmation of the result. A scheduling change reduces waiting time on comparable workloads while retaining the same checking and reliability standards. | E02 covers reduced checking time on matched inputs. Faster queue handling does not change submission priority. |
| **F08** Important bug, security or integrity finding | Report an independently verified material bug or integrity finding through the appropriate channel. A responsibly submitted report receives corroboration and a disposition describing the verified impact. | D10 addresses systemic scope. One report appearing in both categories may establish a single finding. |
| **F09** Documentation, reproducibility or accessibility improvement | Improve someone’s ability to access, reproduce or complete a defined task. An independent contributor completes a previously blocked verification task using revised accessible instructions. | F04 concerns mathematical understanding. Adding a page alone does not establish the usability improvement. |
| **F10** Other valuable work, including applicable non-Lean programmes | Deliver a verified outcome under the published rules of a named, authorized programme. A contributor completes an authorized compute assignment with an independently verified useful deliverable and reconciled compensation. | F07 concerns an infrastructure improvement. Check authorization, actual delivery and prior compensation before valuing a service. |

## Paper review cases

Start with **Missing lemma**, **Same transfer in several forms** and **A useful tool before adoption** for a short review. Before opening a suggested reading, identify the contributions, the people involved, the evidence you would need, and which category or categories fit. If two readers choose different labels, check whether they still agree about who contributed what. A disagreement about eligibility, attribution or timing is a question for the team.

### Missing lemma

A identifies the exact missing inequality. B proves it. C combines that proof with two existing results.

Record what was possible after each step, the relevant artifacts and the contributor responsible. What work did the assembly add?

<details>
<summary>Suggested reading</summary>

B04 can describe identifying the exact obstacle. A04 can describe a verified useful lemma. Consider B06 if accepted assembly adds an independently attributable benefit, and A01 if the exact target is settled. Preserve the roles in each step.

</details>

### Two kinds of strategy

A publishes a plan. B independently demonstrates that the proposed method avoids a blocking condition. No team has changed direction yet.

What did A’s plan establish when it was submitted? What did B’s demonstration add? Which dated artifacts show the difference? If a team later adopts the plan, what additional benefit, if any, would that establish?

<details>
<summary>Suggested reading</summary>

B05 may fit the demonstrated strategy advantage. B03 becomes relevant if the plan actually changes a project decision.

</details>

### Same transfer in several forms

A contributor finds a published theorem, links its Mathlib declaration and sends a checked substitution that resolves a blocker.

Which obligation became solvable? If the handoff had no downstream use yet, what would establish standalone usefulness?

<details>
<summary>Suggested reading</summary>

C02, C03 and C07 can describe one transfer. Preserve the author, formalizer and finder roles. Check later proof work separately.

</details>

### A negative result

One run times out. A separate submission exhausts every allowed case in a specified finite search and excludes a proposed approach.

Which mathematical cases were covered? What evidence distinguishes a search limitation from a verifier fault?

<details>
<summary>Suggested reading</summary>

C06 can fit the checked exclusion. D08 may fit an independently reproduced material verifier failure. A lone timeout establishes neither.

</details>

### A useful tool before adoption

A new dataset enables an independent benchmark. Later two groups use it on different targets and record their improvements.

Could the capability be demonstrated at the first receipt? What was added by later use, and which recorded effects already cover it?

<details>
<summary>Suggested reading</summary>

F06 describes the verified initial capability. E06 needs separately evidenced, attributable gains from actual cross-target use.

</details>

### Wiki contribution

A Wiki entry links two equivalent formulations, explains a missing step, and gives a reproducible example for readers.

What changed for a named target or reader task? Which descriptions refer to one benefit? Preserve the sources and earlier authors.

<details>
<summary>Suggested reading</summary>

C08 may fit a verified connection, F04 an explanation that improves understanding, or F09 improved reproduction. A demonstrated equivalence may fit A09.

</details>

### An earlier solution and a catalogue repair

A finds a dated theorem. B verifies that its hypotheses and conclusion cover the entire registered problem. C then establishes that two catalogue entries describe that same problem and submits an accepted repair.

Did the prior theorem settle the entire target? Which two entries were duplicates? What did the repair change, and who supplied each part?

<details>
<summary>Suggested reading</summary>

A and B supply evidence for C01. C’s verified repair can fit F02. D02 would require a separately documented, bounded novelty search. Checking the applicability of one known theorem does not establish that such a search occurred.

</details>

### Diagnosis and repair

A identifies a reversed quantifier and an independent reviewer confirms the mismatch against the source. B supplies the accepted formalization that restores the intended meaning.

Who established the mismatch? What evidence proves the repair restores scope? Which benefits are distinct or jointly produced?

<details>
<summary>Suggested reading</summary>

D05 may fit the independently established mismatch before repair. D07 needs an accepted repair. Preserve both contributors’ roles.

</details>

### Donated compute or service

One person offers GPU time. Another completes a commissioned checking assignment. A third improves queue scheduling.

What useful work was delivered, under what terms, and what was already compensated? Preserve submission order when scheduling changes.

<details>
<summary>Suggested reading</summary>

F10 requires a named programme, authorized delivery and verified outcome. F07 may fit the independently measured scheduling improvement.

</details>

### Competing submissions across routes

A files a lemma through the ordinary route. B files an equivalent lemma through fast track. Reviewers verify B’s filing first and A’s original later.

What evidence identifies the exact artifact and its original eligible receipt? Who submitted each artifact? What changed if B also supplied a separately useful result?

<details>
<summary>Suggested reading</summary>

A04 can describe both filings. Under the proposal, final priority for the same benefit follows the earliest eligible receipt once artifact identity, eligibility and equivalence are established. Preserve any distinct contribution by B. If the evidence leaves material uncertainty, hold the disputed credit. One proposal would label any visible provisional recognition and exclude it from earned balances and rankings until entitlement is established.

</details>

**Variant for the same contributor.** A also retries their own identical artifact after a policy change. B had an eligible filing between A’s two receipts. What should happen if only verification of A’s original was delayed? What if A’s original eligibility was unresolved?

<details>
<summary>Suggested reading of the retry</summary>

Match A’s contributor identity, artifact, claim, target and applicable verification context. If independent evidence establishes that A’s original already met the requirements, the proposed receipt-time rule retains its priority. If A’s original eligibility is uncertain, later verification of the bytes cannot by itself establish the missing historical fact. Record what could resolve the uncertainty. The historical policy for a correction remains a team decision. [First team review](review-map.md#first-team-review)

</details>

The [evidence and overlap reference](https://github.com/AlfredMelson/open-math-agents/blob/7b89561ebeec8b0fd1d224c8a0363128371f9de8/lib/recognition/policy/category-reference.json) and [scoring-family crosswalk](https://github.com/AlfredMelson/open-math-agents/blob/7b89561ebeec8b0fd1d224c8a0363128371f9de8/docs/contribution-points/scoring-family-crosswalk.md#category-crosswalk) describe the engineering work behind the examples.
