# Next exact targets: source-pinned w01 handoff

Prepared at **2026-11-30 07:09:02 UTC**. Repository scope: **tharunekam/open-math-agents only**.

This package records a read-only admission audit and complete ordinary proof routes for three registered obligations. It contains original source snapshots, not newly implemented Lean proofs. No target was claimed, no proof was compiled, and no remote mutation was made.

## Ownership and execution boundary

At CONTROL revision **354**, all ten workers had live leases. Worker **w01**, generation **9**, was held by **w01-controller-review-20261130T0701Z**. Worker w07 was also newly held. This handoff does not authorize taking either live worker's branch or lease.

All three exact IDs below hash to w01 under the existing rule:

    1 + int(SHA256(exact_target_id_utf8).hexdigest(), 16) % 10

The live w01 owner can use this handoff after completing Erdős 386 H1. Another run must wait for a genuinely free identity or perform a separate permitted review. Immediately before development or publication, refresh main, CONTROL, exact-file competitors, ancestor/descendant closure and recorded status, then use the original coordinator to acquire current worker and exact-target fences. This historical snapshot is not a lease.

## Source and admission snapshot

Main: **8f25765fb90e6a449159638d3082a1cd62b03583**.

The full main tree was inspected for exact and related proof/reduction paths. For the Erdős 647 and 665 candidates, their full problem prefixes each contain only the one R1 reduction and no proof file. For union coloring, the prefix contains R1 and R2 but no proof files; neither reduction has a completely proved family of children. None of the selected H1s has a descendant reduction. Therefore the inspected tree supplies no direct or compositional closure of these selected targets.

All changed filenames in the four open selected-repository PRs were read:

| PR | Observed head | Complete changed-file scope |
| --- | --- | --- |
| 26 | 95c123c171c01a23a9c2e81ce28a920187d44e58 | helper-verifier/request.json |
| 17 | 1f9c4568cba8baeca7624f380063a4822137dc40 | helper-verifier/request.json |
| 16 | 41ab0c418f4324d1740626dfdf4b2ed0fb49464f | Erdős 827 R1.H3.R3.H2 proof |
| 3 | 56f9ecb03a771e05ab00605a881f604ddc0e4874 | Green14 gap-112 H1 proof |

None overlaps these targets or their ancestors/descendants. CONTROL revision 354 has no corresponding exact target record or assignment. The same-repository open-issue query found no matches. Local status_overrides, settled_elsewhere and elsewhere_cleared snapshots contain no corresponding entries. The pending snapshot generated 2026-11-27T23:12Z contains only an old root statement entry for the union-coloring problem; it contains no exact H1 proof entry. That historical external PR was not followed.

These are time-specific observations, not a guarantee of availability at a later turn. NEXT_TARGETS.json records source identities, target hashes, file scopes and flags in machine-readable form. SHA256SUMS.json records the exact local source bytes after Git blob identity verification.

## 1. First recommendation: Erdős 647 divisor-excess limit bridge

**Exact ID:** Erdos647.erdos_647.variants.lim.R1.H1  
**Expected import:** OMAReductions.R_Erdos647_erdos_647_variants_lim_R1  
**Exact target type:** OMA.R_Erdos647_erdos_647_variants_lim_R1.H1  
**Reduction Git blob:** 9d5d9d9ede68364eba9f7add0a855246f6b73f37  
**Target-ID SHA-256:** 3863e38a22ae813ec263429154f181d409aaf041c65d5ffb96ac3fb97dc28030

[Original pinned reduction](https://github.com/tharunekam/open-math-agents/blob/8f25765fb90e6a449159638d3082a1cd62b03583/reductions/Erdos647.erdos_647.variants.lim.R1.lean). The exact source is copied under sources/reductions/.

### Literal obligation

~~~lean
def H1 : Prop :=
  (∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ m : ℕ,
    m < n ∧ n + M ≤ m + m.divisors.card) →
  atTop.Tendsto (fun n ↦ ⨆ m : Fin n, σ 0 m + m - n) atTop
~~~

### Complete ordinary proof

Fix any natural lower bound M. Obtain N from the premise. For each n ≥ N, choose the supplied m < n with n + M ≤ m + m.divisors.card. The identity σ₀(m) = m.divisors.card converts this into n + M ≤ σ₀(m) + m. Hence M ≤ σ₀(m) + m - n, where subtraction is natural truncated subtraction. The additive inequality is precisely what justifies this subtraction step.

The chosen m defines an actual member of Fin n. Its summand is bounded by the finite supremum, so M ≤ sup_{j<n}(σ₀(j) + j - n). This holds eventually for every M and is exactly convergence to atTop.

The empty Fin 0 endpoint is harmless: whenever the witness is used, m < n already implies n > 0. No extraneous positivity or endpoint hypothesis is added.

### Formalization route and residual implementation checks

Use the order characterization of Tendsto to atTop and the eventual-atTop threshold criterion. Rewrite σ₀ by the pinned divisor-count lemma; alternatively unfold its finite divisor sum and simplify the zero exponent. Use finite-range boundedness for le_ciSup at ⟨m, hm⟩, and natural arithmetic for the truncated subtraction.

The mathematical implication is complete. Pinned theorem names/coercions still require actual compilation. No analytic theorem, computation search, finite bound or new axiom is needed.

**Expected difficulty:** very low compared with the other two candidates.

**Scope:** this proves the registered implication H1 only. H2 remains the open divisor-count witness assertion; the Erdős limit conjecture is not established by H1 alone.

## 2. Erdős 665 pairwise-balanced-design and square-root bridge

**Exact ID:** Erdos665.erdos_665.R1.H1  
**Expected import:** OMAReductions.R_Erdos665_erdos_665_R1  
**Exact target type:** OMA.R_Erdos665_erdos_665_R1.H1  
**Reduction Git blob:** 2051b9c8fca4164b173583f2dfb4fdeb4085aca4  
**Target-ID SHA-256:** efc7caf7386054ac1311e1390a6b24845e0228f176d0d10c0816cac4d8400848

[Original pinned reduction](https://github.com/tharunekam/open-math-agents/blob/8f25765fb90e6a449159638d3082a1cd62b03583/reductions/Erdos665.erdos_665.R1.lean).

### Literal obligation

~~~lean
def H1 : Prop :=
  (
  ∃ C N : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N ≤ n →
    ∃ H : Finset (Finset (Fin n)),
      (∀ e ∈ H, 2 ≤ e.card ∧ e.card < n ∧ n < (e.card + C) ^ 2) ∧
      ∀ x y : Fin n, x ≠ y → ∃! e, e ∈ H ∧ x ∈ e ∧ y ∈ e
  ) →
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∃ H : Finset (Finset (Fin n)), H.IsPairwiseBalancedDesign ∧
      ∀ e ∈ H, e.card < n ∧ Real.sqrt n - C < e.card
~~~

### Complete ordinary proof

Choose the same constant, now interpreted as the positive real number C. Keep the same threshold N and the same block family H. The lower block sizes and unique block for each pair are exactly the provided data for the pairwise-balanced-design interface; retain the original |e| < n bound.

For each block, cast n < (|e| + C)² into the reals. Since |e| + C > 0 and sqrt(n) ≥ 0, this implies sqrt(n) < |e| + C. Rearranging gives sqrt(n) - C < |e|. This preserves strictness and uses no change to the constant.

The original snapshotted Erdős 665 statement in data/fc_files.json.gz was read: its block-family quantifiers and real square-root conclusion agree with this reduction.

### Formalization route and residual implementation checks

Unpack the witnesses C,N and the block family. Transfer 1 ≤ C to positivity of (C : ℝ), use eventually n ≥ N, and unfold/check the exact Finset.IsPairwiseBalancedDesign interface. Cast the square inequality. The final comparison can use the square-root order lemma or Real.sq_sqrt together with nonnegativity and nlinarith.

The exact design constructor/definition and cast simplification remain implementation checks. This package does not assert they were compiled.

**Expected difficulty:** low; slightly more interface work than Erdős 647.

**Scope:** H1 is the reconstruction implication. The natural design-existence assertion H2 and the parent conjecture remain open.

## 3. Union coloring for a forest of maximum degree two

**Exact ID:** opg-coloring-the-union-of-degenerate-graphs.R2.H1  
**Expected import:** OMAReductions.R_opg_coloring_the_union_of_degenerate_graphs_R2  
**Exact target type:** OMA.R_opg_coloring_the_union_of_degenerate_graphs_R2.H1  
**Reduction Git blob:** 0392cff2ddc43b8529ff2d9477c8df87f18c486a  
**Statement Git blob:** bc100376a1291599da27575738280e6d0119a280  
**Target-ID SHA-256:** 9dcfc962a46b3b8a87abb8f25d2426f7e831d4246990994f098a9c3812f3b598

[Original pinned reduction](https://github.com/tharunekam/open-math-agents/blob/8f25765fb90e6a449159638d3082a1cd62b03583/reductions/opg-coloring-the-union-of-degenerate-graphs.R2.lean). Both the original statement and the related R1 infrastructure are copied under sources/.

### Literal obligation

~~~lean
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G₁ G₂ : SimpleGraph V)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj],
    IsDegenerate G₁ 1 → IsDegenerate G₂ 2 →
    (∀ v, (Finset.univ.filter (fun w => G₁.Adj v w)).card ≤ 2) →
    (G₁ ⊔ G₂).Colorable 5
~~~

Here the statement source defines IsDegenerate G k as: every nonempty finite vertex subset S contains a vertex v with at most k neighbors in S.

### Complete ordinary proof

For any nonempty S, 2-degeneracy of G₂ supplies v ∈ S with at most two G₂-neighbors in S. Its total G₁-degree is at most two, and therefore it has at most two G₁-neighbors in S. The union-neighbor set is the union of these two neighbor sets and has size at most four. Thus G₁ ∪ G₂ is 4-degenerate.

Every finite 4-degenerate graph is 5-colorable. Induct on vertex count: the empty graph has an empty coloring; otherwise remove a vertex of degree at most four, apply the induction hypothesis to the induced remainder, and choose a color absent from the at-most-four colors used on its neighbors. Assign that color to the removed vertex. Every old edge remains properly colored, and every edge touching the removed vertex joins distinct colors.

This proves the complete max-degree-two special case for all finite cardinalities. The forest assumption is retained in the literal target even though the argument needs only its supplied maximum-degree bound.

### Reusable checked-source infrastructure

The same problem's R1 source has Git blob 093ae51b285bd12640f4f87f77ff67f5cebbfcdb. Its proved lemmas include:

- isDegenerate_induce
- exists_degeneracy_order
- colorable_induce_of_subset
- colorable_comap_equiv
- colorable_of_card_le
- An explicit neighbor-color exclusion construction in min_degree_ge_five

Those proof bodies do not require proving R1's open H1/H2/H3. They are useful source patterns, but this audit did not establish that the submission gate permits importing the unrelated R1 module. Check the allowed imports first. If necessary, reproduce the needed elementary helpers in the single submitted proof file with attribution.

### Residual implementation work

Finite coloring extension, induced-subtype cardinalities, and decidable-adjacency instance reconciliation are the main Lean work. Avoid importing or invoking the original statement's admitted main theorem. Actual transitive axiom auditing remains mandatory.

**Expected difficulty:** moderate. This is the most substantive new special-case theorem among the three.

**Scope:** the remaining case where G₁ has a vertex of degree at least three is R2.H2. Neither this handoff nor a proof of H1 settles that case or the parent conjecture.

## Review status

All mathematical arguments in this document were checked against the literal selected source statements. None is a claim of new mathematical discovery. None is a kernel verdict. No external-project status was inferred, and no historical external PR was followed.

The next executor should keep ordinary review, actual compilation/axiom acceptance, selected-repository publication, and parent-problem closure as distinct recorded facts.

