/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Toolbloxindex (upstream commit 1028c0f11b615441f86ab314423b6f6e22b45e72).
Proof from @LocalSymmetry (PR #199020, commit c6db21cf6d69416b2bd03b0c205ce811c18a0304).
Source: https://github.com/lefttosolve2/open-math-agents/blob/c6db21cf6d69416b2bd03b0c205ce811c18a0304/proofs/mo-145386.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_145386

-- Problem: Quasi-isometry of giant components in Erdos-Renyi graphs
-- Upstream: formal-conjectures statements/mo-145386.lean:0 (declaration OMA.S_mo_145386.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory
open scoped ENNReal

namespace Mo145386Disproof

private lemma measurableSet_singleton_graph {n : ℕ} (G : SimpleGraph (Fin n)) :
    MeasurableSet ({G} : Set (SimpleGraph (Fin n))) := by
  have h : ({G} : Set (SimpleGraph (Fin n))) = SimpleGraph.edgeSet ⁻¹' {G.edgeSet} := by
    ext H
    simp
  rw [h]
  exact SimpleGraph.measurable_edgeSet (MeasurableSet.singleton _)

private def allEdges (n : ℕ) : Finset (Sym2 (Fin n)) :=
  (⊤ : SimpleGraph (Fin n)).edgeFinset

private lemma mem_allEdges {n : ℕ} {e : Sym2 (Fin n)} :
    e ∈ allEdges n ↔ ¬ e.IsDiag := by
  simp [allEdges]

private lemma card_allEdges (n : ℕ) : (allEdges n).card = n.choose 2 := by
  simpa [allEdges] using
    (SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n))

private lemma edgeFinset_subset_allEdges {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : G.edgeFinset ⊆ allEdges n := by
  intro e he
  rw [mem_allEdges]
  exact G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he)

private noncomputable def graphEquivEdges (n : ℕ) :
    SimpleGraph (Fin n) ≃ {E : Finset (Sym2 (Fin n)) // E ⊆ allEdges n} := by
  classical
  exact
    { toFun := fun G => ⟨G.edgeFinset, edgeFinset_subset_allEdges G⟩
      invFun := fun E => SimpleGraph.fromEdgeSet (E.1 : Set (Sym2 (Fin n)))
      left_inv := fun G => by
        change SimpleGraph.fromEdgeSet (G.edgeFinset : Set (Sym2 (Fin n))) = G
        rw [SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]
      right_inv := fun E => by
        apply Subtype.ext
        ext e
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
          Finset.mem_coe]
        constructor
        · exact fun h => h.1
        · intro he
          exact ⟨he, mem_allEdges.mp (E.2 he)⟩ }

private lemma binomialRandom_singleton_finset {n : ℕ} (p : unitInterval)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (SimpleGraph.binomialRandom (Fin n) p) {G} =
      (↑(unitInterval.toNNReal p) : ℝ≥0∞) ^ G.edgeFinset.card *
        (↑(unitInterval.toNNReal (unitInterval.symm p)) : ℝ≥0∞) ^
          ((allEdges n).card - G.edgeFinset.card) := by
  rw [SimpleGraph.binomialRandom_singleton]
  have hnc : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset G, Set.ncard_coe_finset]
  rw [hnc, Nat.card_fin, card_allEdges]

private lemma sum_prod_mul_binomialRandom {n : ℕ} (p : unitInterval)
    (f g : Sym2 (Fin n) → ℝ≥0∞) :
    letI := Classical.decEq (SimpleGraph (Fin n))
    ∑ G : SimpleGraph (Fin n),
      (letI := Classical.decRel G.Adj;
        (∏ e ∈ G.edgeFinset, f e) * (∏ e ∈ allEdges n \ G.edgeFinset, g e)) *
        (SimpleGraph.binomialRandom (Fin n) p) {G} =
      ∏ e ∈ allEdges n,
        (f e * (↑(unitInterval.toNNReal p) : ℝ≥0∞) +
          g e * (↑(unitInterval.toNNReal (unitInterval.symm p)) : ℝ≥0∞)) := by
  classical
  let q : ℝ≥0∞ := ↑(unitInterval.toNNReal p)
  let q' : ℝ≥0∞ := ↑(unitInterval.toNNReal (unitInterval.symm p))
  rw [Finset.prod_add]
  have hrew :
      ∑ G : SimpleGraph (Fin n),
        ((∏ e ∈ G.edgeFinset, f e) * (∏ e ∈ allEdges n \ G.edgeFinset, g e)) *
          (SimpleGraph.binomialRandom (Fin n) p) {G} =
      ∑ E ∈ (allEdges n).powerset,
        (∏ e ∈ E, f e * q) * (∏ e ∈ allEdges n \ E, g e * q') := by
    refine Finset.sum_nbij (fun G => G.edgeFinset) ?_ ?_ ?_ ?_
    · intro G _
      exact Finset.mem_powerset.mpr (edgeFinset_subset_allEdges G)
    · intro G₁ _ G₂ _ h
      have h1 : (graphEquivEdges n) G₁ = (graphEquivEdges n) G₂ := Subtype.ext h
      exact (graphEquivEdges n).injective h1
    · intro E hE
      have hsub : E ⊆ allEdges n := Finset.mem_powerset.mp hE
      let G := (graphEquivEdges n).symm ⟨E, hsub⟩
      refine ⟨G, Finset.mem_univ _, ?_⟩
      have hG := (graphEquivEdges n).apply_symm_apply ⟨E, hsub⟩
      exact congrArg Subtype.val hG
    · intro G _
      rw [binomialRandom_singleton_finset p G]
      have hsub : G.edgeFinset ⊆ allEdges n := edgeFinset_subset_allEdges G
      have hcard : (allEdges n \ G.edgeFinset).card = (allEdges n).card - G.edgeFinset.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.prod_const, hcard]
      ring
  exact hrew

private lemma toNNReal_add_symm (p : unitInterval) :
    (↑(unitInterval.toNNReal p) : ℝ≥0∞) +
      (↑(unitInterval.toNNReal (unitInterval.symm p)) : ℝ≥0∞) = 1 := by
  norm_cast
  ext
  simp [unitInterval.symm]

private lemma measure_eq_sum_singleton_graph {n : ℕ} (p : unitInterval)
    (S : Set (SimpleGraph (Fin n))) :
    letI := Classical.decPred (· ∈ S)
    (SimpleGraph.binomialRandom (Fin n) p) S =
      ∑ G ∈ Finset.univ.filter (· ∈ S), (SimpleGraph.binomialRandom (Fin n) p) {G} := by
  classical
  have : MeasurableSingletonClass (SimpleGraph (Fin n)) := ⟨measurableSet_singleton_graph⟩
  have hS : (Finset.univ.filter (· ∈ S) : Set (SimpleGraph (Fin n))) = S := by
    ext G; simp
  rw [MeasureTheory.sum_measure_singleton, hS]

private lemma binomialRandom_subset_edges {n : ℕ} (p : unitInterval)
    (F : Finset (Sym2 (Fin n))) (hF : F ⊆ allEdges n) :
    (SimpleGraph.binomialRandom (Fin n) p)
      {G : SimpleGraph (Fin n) | (F : Set (Sym2 (Fin n))) ⊆ G.edgeSet} =
      (↑(unitInterval.toNNReal p) : ℝ≥0∞) ^ F.card := by
  classical
  let q : ℝ≥0∞ := ↑(unitInterval.toNNReal p)
  let q' : ℝ≥0∞ := ↑(unitInterval.toNNReal (unitInterval.symm p))
  have hsum := sum_prod_mul_binomialRandom (n := n) p (fun _ => 1) (fun e => if e ∈ F then 0 else 1)
  have hRHS :
      ∏ e ∈ allEdges n,
        (1 * q + (if e ∈ F then (0 : ℝ≥0∞) else 1) * q') = q ^ F.card := by
    rw [← Finset.prod_sdiff hF]
    have h1 : ∏ e ∈ F, (1 * q + (if e ∈ F then (0 : ℝ≥0∞) else 1) * q') = q ^ F.card := by
      calc ∏ e ∈ F, (1 * q + (if e ∈ F then (0 : ℝ≥0∞) else 1) * q')
          = ∏ _e ∈ F, q := Finset.prod_congr rfl (fun e he => by simp [he])
        _ = q ^ F.card := Finset.prod_const q
    have h2 : ∏ e ∈ allEdges n \ F, (1 * q + (if e ∈ F then (0 : ℝ≥0∞) else 1) * q') = 1 := by
      calc ∏ e ∈ allEdges n \ F, (1 * q + (if e ∈ F then (0 : ℝ≥0∞) else 1) * q')
          = ∏ _e ∈ allEdges n \ F, (1 : ℝ≥0∞) := Finset.prod_congr rfl (fun e he => by
              have hne : e ∉ F := (Finset.mem_sdiff.mp he).2
              simp [hne, q, q', toNNReal_add_symm])
        _ = 1 := Finset.prod_const_one
    rw [h1, h2, one_mul]
  rw [measure_eq_sum_singleton_graph, ← hRHS, ← hsum]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun G _ => ?_
  have hiff : G ∈ {G : SimpleGraph (Fin n) | (F : Set (Sym2 (Fin n))) ⊆ G.edgeSet} ↔
      F ⊆ G.edgeFinset := by
    change (F : Set (Sym2 (Fin n))) ⊆ G.edgeSet ↔ F ⊆ G.edgeFinset
    rw [← SimpleGraph.coe_edgeFinset G, Finset.coe_subset]
  by_cases hG : F ⊆ G.edgeFinset
  · rw [if_pos (hiff.mpr hG)]
    have hprod : ∏ e ∈ allEdges n \ G.edgeFinset, (if e ∈ F then (0 : ℝ≥0∞) else 1) = 1 := by
      apply Finset.prod_eq_one
      intro e he
      have hne : e ∉ F := fun h => (Finset.mem_sdiff.mp he).2 (hG h)
      simp [hne]
    simp [hprod]
  · rw [if_neg (fun h => hG (hiff.mp h))]
    rcases Finset.not_subset.mp hG with ⟨e, heF, heG⟩
    have he_sdiff : e ∈ allEdges n \ G.edgeFinset := Finset.mem_sdiff.mpr ⟨hF heF, heG⟩
    have hprod : ∏ e' ∈ allEdges n \ G.edgeFinset, (if e' ∈ F then (0 : ℝ≥0∞) else 1) = 0 :=
      Finset.prod_eq_zero he_sdiff (by simp [heF])
    simp [hprod]

private lemma binomialRandom_disjoint_edges {n : ℕ} (p : unitInterval)
    (F : Finset (Sym2 (Fin n))) (hF : F ⊆ allEdges n) :
    (SimpleGraph.binomialRandom (Fin n) p)
      {G : SimpleGraph (Fin n) | Disjoint (F : Set (Sym2 (Fin n))) G.edgeSet} =
      (↑(unitInterval.toNNReal (unitInterval.symm p)) : ℝ≥0∞) ^ F.card := by
  classical
  let q : ℝ≥0∞ := ↑(unitInterval.toNNReal p)
  let q' : ℝ≥0∞ := ↑(unitInterval.toNNReal (unitInterval.symm p))
  have hsum := sum_prod_mul_binomialRandom (n := n) p (fun e => if e ∈ F then 0 else 1) (fun _ => 1)
  have hRHS :
      ∏ e ∈ allEdges n,
        ((if e ∈ F then (0 : ℝ≥0∞) else 1) * q + 1 * q') = q' ^ F.card := by
    rw [← Finset.prod_sdiff hF]
    have h1 : ∏ e ∈ F, ((if e ∈ F then (0 : ℝ≥0∞) else 1) * q + 1 * q') = q' ^ F.card := by
      calc ∏ e ∈ F, ((if e ∈ F then (0 : ℝ≥0∞) else 1) * q + 1 * q')
          = ∏ _e ∈ F, q' := Finset.prod_congr rfl (fun e he => by simp [he])
        _ = q' ^ F.card := Finset.prod_const q'
    have h2 : ∏ e ∈ allEdges n \ F, ((if e ∈ F then (0 : ℝ≥0∞) else 1) * q + 1 * q') = 1 := by
      calc ∏ e ∈ allEdges n \ F, ((if e ∈ F then (0 : ℝ≥0∞) else 1) * q + 1 * q')
          = ∏ _e ∈ allEdges n \ F, (1 : ℝ≥0∞) := Finset.prod_congr rfl (fun e he => by
              have hne : e ∉ F := (Finset.mem_sdiff.mp he).2
              simp [hne, q, q', toNNReal_add_symm])
        _ = 1 := Finset.prod_const_one
    rw [h1, h2, one_mul]
  rw [measure_eq_sum_singleton_graph, ← hRHS, ← hsum]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun G _ => ?_
  have hiff : G ∈ {G : SimpleGraph (Fin n) | Disjoint (F : Set (Sym2 (Fin n))) G.edgeSet} ↔
      Disjoint F G.edgeFinset := by
    change Disjoint (F : Set (Sym2 (Fin n))) G.edgeSet ↔ Disjoint F G.edgeFinset
    rw [← SimpleGraph.coe_edgeFinset G, Finset.disjoint_coe]
  by_cases hG : Disjoint F G.edgeFinset
  · rw [if_pos (hiff.mpr hG)]
    have hprod : ∏ e ∈ G.edgeFinset, (if e ∈ F then (0 : ℝ≥0∞) else 1) = 1 := by
      apply Finset.prod_eq_one
      intro e he
      have hne : e ∉ F := Finset.disjoint_right.mp hG he
      simp [hne]
    simp [hprod]
  · rw [if_neg (fun h => hG (hiff.mp h))]
    rw [Finset.not_disjoint_iff] at hG
    rcases hG with ⟨e, heF, heG⟩
    have hprod : ∏ e' ∈ G.edgeFinset, (if e' ∈ F then (0 : ℝ≥0∞) else 1) = 0 :=
      Finset.prod_eq_zero heG (by simp [heF])
    simp [hprod]

private lemma binomialRandom_edge_mgf {n : ℕ} (p : unitInterval) (t : ℝ≥0∞) :
    letI := Classical.decEq (SimpleGraph (Fin n))
    ∑ G : SimpleGraph (Fin n),
      (letI := Classical.decRel G.Adj; t ^ G.edgeFinset.card) *
        (SimpleGraph.binomialRandom (Fin n) p) {G} =
      (t * (↑(unitInterval.toNNReal p) : ℝ≥0∞) +
        (↑(unitInterval.toNNReal (unitInterval.symm p)) : ℝ≥0∞)) ^ (n.choose 2) := by
  classical
  have hsum := sum_prod_mul_binomialRandom (n := n) p (fun _ => t) (fun _ => 1)
  simpa [Finset.prod_const, card_allEdges] using hsum

private lemma binomialRandom_upper_tail {n : ℕ} (p : unitInterval)
    (A : Finset (Sym2 (Fin n))) (hA : A ⊆ allEdges n) (m : ℕ) :
    (SimpleGraph.binomialRandom (Fin n) p)
      {G : SimpleGraph (Fin n) |
        letI := Classical.decRel G.Adj
        m ≤ (G.edgeFinset ∩ A).card} ≤
      (A.card.choose m : ℝ≥0∞) * (↑(unitInterval.toNNReal p) : ℝ≥0∞) ^ m := by
  classical
  have hsub :
      {G : SimpleGraph (Fin n) |
        letI := Classical.decRel G.Adj
        m ≤ (G.edgeFinset ∩ A).card} ⊆
      ⋃ F ∈ A.powersetCard m,
        {G : SimpleGraph (Fin n) | (F : Set (Sym2 (Fin n))) ⊆ G.edgeSet} := by
    intro G hG
    change m ≤ (G.edgeFinset ∩ A).card at hG
    rcases Finset.exists_subset_card_eq hG with ⟨F, hFsub, hFcard⟩
    refine Set.mem_iUnion₂.mpr ⟨F, Finset.mem_powersetCard.mpr ⟨hFsub.trans Finset.inter_subset_right, hFcard⟩, ?_⟩
    change (F : Set (Sym2 (Fin n))) ⊆ G.edgeSet
    rw [← SimpleGraph.coe_edgeFinset G, Finset.coe_subset]
    exact hFsub.trans Finset.inter_subset_left
  calc (SimpleGraph.binomialRandom (Fin n) p)
        {G : SimpleGraph (Fin n) |
          letI := Classical.decRel G.Adj
          m ≤ (G.edgeFinset ∩ A).card}
      ≤ (SimpleGraph.binomialRandom (Fin n) p)
          (⋃ F ∈ A.powersetCard m,
            {G : SimpleGraph (Fin n) | (F : Set (Sym2 (Fin n))) ⊆ G.edgeSet}) :=
        measure_mono hsub
    _ ≤ ∑ F ∈ A.powersetCard m,
          (SimpleGraph.binomialRandom (Fin n) p)
            {G : SimpleGraph (Fin n) | (F : Set (Sym2 (Fin n))) ⊆ G.edgeSet} :=
        MeasureTheory.measure_biUnion_finset_le _ _
    _ = ∑ _F ∈ A.powersetCard m, (↑(unitInterval.toNNReal p) : ℝ≥0∞) ^ m := by
        refine Finset.sum_congr rfl fun F hF => ?_
        rcases Finset.mem_powersetCard.mp hF with ⟨hFA, hFcard⟩
        rw [binomialRandom_subset_edges p F (hFA.trans hA), hFcard]
    _ = (A.card.choose m : ℝ≥0∞) * (↑(unitInterval.toNNReal p) : ℝ≥0∞) ^ m := by
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

private lemma choose_mul_pow_le_exp {N m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    (N.choose m : ℝ) * x ^ m ≤ (Real.exp 1 * (N : ℝ) * x / (m : ℝ)) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have h1 : (N.choose m : ℝ) ≤ (N : ℝ) ^ m / (m.factorial : ℝ) :=
    Nat.choose_le_pow_div m N
  have h2 : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) := by
    calc (m : ℝ) ^ m / (m.factorial : ℝ)
        ≤ ∑ i ∈ Finset.range (m + 1), (m : ℝ) ^ i / (i.factorial : ℝ) :=
          Finset.single_le_sum (f := fun i => (m : ℝ) ^ i / (i.factorial : ℝ))
            (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))
      _ ≤ Real.exp (m : ℝ) := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg m) (m + 1)
  have h3 : 1 / (m.factorial : ℝ) ≤ (Real.exp 1 / (m : ℝ)) ^ m := by
    rw [div_pow, ← Real.exp_nat_mul, mul_one]
    have hpow_pos : (0 : ℝ) < (m : ℝ) ^ m := pow_pos hm_pos m
    rw [div_le_div_iff₀ hfac_pos hpow_pos, one_mul]
    exact (div_le_iff₀ hfac_pos).mp h2
  calc (N.choose m : ℝ) * x ^ m
      ≤ ((N : ℝ) ^ m / (m.factorial : ℝ)) * x ^ m := by gcongr
    _ = (1 / (m.factorial : ℝ)) * ((N : ℝ) ^ m * x ^ m) := by ring
    _ ≤ (Real.exp 1 / (m : ℝ)) ^ m * ((N : ℝ) ^ m * x ^ m) := by gcongr
    _ = (Real.exp 1 * (N : ℝ) * x / (m : ℝ)) ^ m := by
        rw [← mul_pow, ← mul_pow]
        congr 1
        ring

private lemma pow_div_factorial_le_half {k : ℕ} (hk : 72 ≤ k) :
    (36 : ℝ) ^ k / (k.factorial : ℝ) ≤ (36 : ℝ) ^ 72 * (1 / 2 : ℝ) ^ (k - 72) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h1 : (1 : ℝ) ≤ ((72 : ℕ).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos 72
    simp only [Nat.sub_self, pow_zero, mul_one]
    exact div_le_self (by positivity) h1
  | succ m hm ih =>
    have hm_sub : m + 1 - 72 = (m - 72) + 1 := by omega
    rw [hm_sub, pow_succ, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hfac_ne : (m.factorial : ℝ) ≠ 0 := by positivity
    have hstep : (36 : ℝ) / ((m : ℝ) + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 2)]
      have hm' : (72 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    calc (36 : ℝ) ^ m * 36 / (((m : ℝ) + 1) * (m.factorial : ℝ))
        = ((36 : ℝ) ^ m / (m.factorial : ℝ)) * (36 / ((m : ℝ) + 1)) := by field_simp
      _ ≤ ((36 : ℝ) ^ 72 * (1 / 2 : ℝ) ^ (m - 72)) * (1 / 2) := by gcongr
      _ = (36 : ℝ) ^ 72 * ((1 / 2 : ℝ) ^ (m - 72) * (1 / 2)) := by ring

private def deltaBound (n : ℕ) : ℕ := 2 * Nat.log 2 n + 100

private lemma ball_card_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ) (v₀ : Fin n) (r : ℕ) :
    letI := Classical.decPred (fun u : Fin n => ∃ p : G.Walk v₀ u, p.length ≤ r)
    (Finset.univ.filter (fun u : Fin n => ∃ p : G.Walk v₀ u, p.length ≤ r)).card ≤
      (Δ + 1) ^ r := by
  classical
  induction r generalizing v₀ with
  | zero =>
    have hsub : Finset.univ.filter (fun u : Fin n => ∃ p : G.Walk v₀ u, p.length ≤ 0) ⊆ {v₀} := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases hu with ⟨p, hp⟩
      have hlen0 : p.length = 0 := Nat.le_zero.mp hp
      cases p with
      | nil => simp
      | cons _ _ => simp at hlen0
    exact (Finset.card_le_card hsub).trans (by simp)
  | succ r ih =>
    let B : Fin n → Finset (Fin n) := fun w =>
      Finset.univ.filter (fun u : Fin n => ∃ p : G.Walk w u, p.length ≤ r)
    have hsub :
        Finset.univ.filter (fun u : Fin n => ∃ p : G.Walk v₀ u, p.length ≤ r + 1) ⊆
        insert v₀ ((G.neighborFinset v₀).biUnion B) := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases hu with ⟨p, hp⟩
      cases p with
      | nil => exact Finset.mem_insert_self _ _
      | @cons _ w _ hadj q =>
        simp only [SimpleGraph.Walk.length_cons] at hp
        refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨w, (G.mem_neighborFinset v₀ w).mpr hadj, ?_⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨q, by omega⟩⟩
    have h1le : 1 ≤ (Δ + 1) ^ r := Nat.one_le_pow r (Δ + 1) (Nat.succ_pos Δ)
    have hdeg : (G.neighborFinset v₀).card ≤ Δ := hΔ v₀
    calc (Finset.univ.filter (fun u : Fin n => ∃ p : G.Walk v₀ u, p.length ≤ r + 1)).card
        ≤ (insert v₀ ((G.neighborFinset v₀).biUnion B)).card := Finset.card_le_card hsub
      _ ≤ ((G.neighborFinset v₀).biUnion B).card + 1 := Finset.card_insert_le _ _
      _ ≤ (∑ w ∈ G.neighborFinset v₀, (B w).card) + 1 := Nat.add_le_add_right Finset.card_biUnion_le 1
      _ ≤ (∑ _w ∈ G.neighborFinset v₀, (Δ + 1) ^ r) + 1 :=
          Nat.add_le_add_right (Finset.sum_le_sum fun w _ => ih w) 1
      _ = (G.neighborFinset v₀).card * (Δ + 1) ^ r + 1 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Δ * (Δ + 1) ^ r + (Δ + 1) ^ r :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hdeg) h1le
      _ = (Δ + 1) ^ (r + 1) := by rw [pow_succ]; ring

private lemma exists_cut_of_all_components_small {n : ℕ} (hn : 6 ≤ n)
    (G : SimpleGraph (Fin n))
    (hsmall : ∀ C : G.ConnectedComponent, C.supp.ncard ≤ 5 * n / 6) :
    ∃ S : Finset (Fin n), n / 6 ≤ S.card ∧ S.card ≤ 5 * n / 6 ∧
      ∀ u ∈ S, ∀ v ∉ S, ¬ G.Adj u v := by
  classical
  have hcomp_card : ∀ C : G.ConnectedComponent, C.supp.toFinset.card = C.supp.ncard := by
    intro C
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  by_cases hmid : ∃ C : G.ConnectedComponent, n / 6 ≤ C.supp.toFinset.card
  · rcases hmid with ⟨C, hC⟩
    refine ⟨C.supp.toFinset, hC, ?_, ?_⟩
    · rw [hcomp_card]; exact hsmall C
    · intro u hu v hv hadj
      apply hv
      rw [Set.mem_toFinset] at hu ⊢
      change G.connectedComponentMk u = C at hu
      change G.connectedComponentMk v = C
      rw [← hu]
      exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable)
  · push Not at hmid
    let unionOf : Finset G.ConnectedComponent → Finset (Fin n) :=
      fun F => F.biUnion (fun C => C.supp.toFinset)
    have hstep : ∀ F : Finset G.ConnectedComponent, n / 6 ≤ (unionOf F).card →
        ∃ F' : Finset G.ConnectedComponent,
          n / 6 ≤ (unionOf F').card ∧ (unionOf F').card ≤ 5 * n / 6 := by
      intro F
      induction F using Finset.induction_on with
      | empty =>
        intro h0
        simp only [unionOf, Finset.biUnion_empty, Finset.card_empty] at h0
        omega
      | @insert C F hCF ih =>
        intro hbig
        by_cases hF : n / 6 ≤ (unionOf F).card
        · exact ih hF
        · refine ⟨insert C F, hbig, ?_⟩
          have hu : unionOf (insert C F) = C.supp.toFinset ∪ unionOf F := by
            simp [unionOf]
          have hle : (unionOf (insert C F)).card ≤ C.supp.toFinset.card + (unionOf F).card := by
            rw [hu]
            exact Finset.card_union_le _ _
          have hC := hmid C
          omega
    have huniv : unionOf Finset.univ = Finset.univ := by
      ext v
      simp only [unionOf, Finset.mem_biUnion, Finset.mem_univ, true_and, Set.mem_toFinset,
        iff_true]
      exact ⟨G.connectedComponentMk v, rfl⟩
    have huniv_card : n / 6 ≤ (unionOf Finset.univ).card := by
      rw [huniv, Finset.card_univ, Fintype.card_fin]
      omega
    rcases hstep Finset.univ huniv_card with ⟨F', hlo, hhi⟩
    refine ⟨unionOf F', hlo, hhi, ?_⟩
    intro u hu v hv hadj
    apply hv
    rcases Finset.mem_biUnion.mp hu with ⟨C, hCF', huC⟩
    refine Finset.mem_biUnion.mpr ⟨C, hCF', ?_⟩
    rw [Set.mem_toFinset] at huC ⊢
    change G.connectedComponentMk u = C at huC
    change G.connectedComponentMk v = C
    rw [← huC]
    exact SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable

private noncomputable def prob36 (n : ℕ) (hn : 36 ≤ n) : unitInterval :=
  ⟨36 / (n : ℝ), by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hn)⟩

private lemma toNNReal_prob36 {n : ℕ} (hn : 36 ≤ n) :
    (↑(unitInterval.toNNReal (prob36 n hn)) : ℝ≥0∞) = ENNReal.ofReal (36 / (n : ℝ)) := by
  rw [ENNReal.ofReal]
  congr 1
  ext
  simp [prob36, Real.toNNReal_of_nonneg (by positivity : (0 : ℝ) ≤ 36 / (n : ℝ))]

private lemma toNNReal_symm_prob36 {n : ℕ} (hn : 36 ≤ n) :
    (↑(unitInterval.toNNReal (unitInterval.symm (prob36 n hn))) : ℝ≥0∞) =
      ENNReal.ofReal (1 - 36 / (n : ℝ)) := by
  have hnn : 0 ≤ 1 - 36 / (n : ℝ) := by
    have h1 : 36 / (n : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hn)
    linarith
  rw [ENNReal.ofReal]
  congr 1
  ext
  simp [prob36, unitInterval.symm, Real.toNNReal_of_nonneg hnn]

private def badDeg (n : ℕ) : Set (SimpleGraph (Fin n)) :=
  {G | letI := Classical.decRel G.Adj; ∃ v : Fin n, deltaBound n < G.degree v}

private lemma measure_badDeg_le {n : ℕ} (hn : 100 ≤ n) :
    (SimpleGraph.binomialRandom (Fin n) (prob36 n (by omega))) (badDeg n) ≤
      ENNReal.ofReal ((36 : ℝ) ^ 72 / (n : ℝ)) := by
  classical
  let p := prob36 n (by omega)
  let k := deltaBound n + 1
  have hsub : badDeg n ⊆ ⋃ v : Fin n,
      {G : SimpleGraph (Fin n) |
        letI := Classical.decRel G.Adj
        k ≤ (G.edgeFinset ∩ (allEdges n).filter (fun e => v ∈ e)).card} := by
    intro G hG
    rcases hG with ⟨v, hv⟩
    refine Set.mem_iUnion.mpr ⟨v, ?_⟩
    change k ≤ (G.edgeFinset ∩ (allEdges n).filter (fun e => v ∈ e)).card
    have hinj : (G.neighborFinset v).card ≤
        (G.edgeFinset ∩ (allEdges n).filter (fun e => v ∈ e)).card := by
      have himg : (G.neighborFinset v).image (fun u => s(v, u)) ⊆
          G.edgeFinset ∩ (allEdges n).filter (fun e => v ∈ e) := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨u, hu, rfl⟩
        have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp hu
        refine Finset.mem_inter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, ?_⟩
        refine Finset.mem_filter.mpr ⟨mem_allEdges.mpr (by simp [hadj.ne]), by simp⟩
      have hcard_eq : ((G.neighborFinset v).image (fun u => s(v, u))).card =
          (G.neighborFinset v).card := by
        apply Finset.card_image_of_injOn
        intro u₁ _ u₂ _ h
        have := Sym2.eq_iff.mp h
        rcases this with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      rw [← hcard_eq]
      exact Finset.card_le_card himg
    have hdeg : G.degree v = (G.neighborFinset v).card := rfl
    omega
  have hstar_card : ∀ v : Fin n, ((allEdges n).filter (fun e => v ∈ e)).card ≤ n := by
    intro v
    have hsub_star : (allEdges n).filter (fun e => v ∈ e) ⊆
        Finset.univ.image (fun u : Fin n => s(v, u)) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨_, hv⟩
      induction e using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, Sym2.eq_swap⟩
    exact (Finset.card_le_card hsub_star).trans
      ((Finset.card_image_le).trans (by simp))
  have hterm : ∀ v : Fin n,
      (SimpleGraph.binomialRandom (Fin n) p)
        {G : SimpleGraph (Fin n) |
          letI := Classical.decRel G.Adj
          k ≤ (G.edgeFinset ∩ (allEdges n).filter (fun e => v ∈ e)).card} ≤
      ENNReal.ofReal ((36 : ℝ) ^ 72 / ((n : ℝ) ^ 2)) := by
    intro v
    have h1 := binomialRandom_upper_tail p ((allEdges n).filter (fun e => v ∈ e))
      (Finset.filter_subset _ _) k
    refine h1.trans ?_
    rw [toNNReal_prob36 (by omega)]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hch_mono : (((allEdges n).filter (fun e => v ∈ e)).card.choose k : ℝ) ≤ (n.choose k : ℝ) := by
      exact_mod_cast Nat.choose_le_choose k (hstar_card v)
    have hch_pow : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) :=
      Nat.choose_le_pow_div k n
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hcancel : ((n : ℝ) ^ k / (k.factorial : ℝ)) * (36 / (n : ℝ)) ^ k =
        (36 : ℝ) ^ k / (k.factorial : ℝ) := by
      rw [div_pow]
      field_simp
    have hk72 : 72 ≤ k := by dsimp [k, deltaBound]; omega
    have hpow2 : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ (k - 72) := by
      have hlog : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
      have hsq : n ^ 2 ≤ 2 ^ (2 * (Nat.log 2 n + 1)) := by
        calc n ^ 2 ≤ (2 ^ (Nat.log 2 n + 1)) ^ 2 := Nat.pow_le_pow_left (le_of_lt hlog) 2
          _ = 2 ^ (2 * (Nat.log 2 n + 1)) := by rw [← pow_mul, mul_comm]
      have hexp : 2 * (Nat.log 2 n + 1) ≤ k - 72 := by dsimp [k, deltaBound]; omega
      have hmono : 2 ^ (2 * (Nat.log 2 n + 1)) ≤ 2 ^ (k - 72) :=
        Nat.pow_le_pow_right (by decide) hexp
      exact_mod_cast hsq.trans hmono
    have hhalf : (1 / 2 : ℝ) ^ (k - 72) ≤ 1 / (n : ℝ) ^ 2 := by
      rw [one_div, inv_pow, one_div]
      exact inv_anti₀ (by positivity) hpow2
    calc ((((allEdges n).filter (fun e => v ∈ e)).card.choose k) : ℝ) * (36 / (n : ℝ)) ^ k
        ≤ (n.choose k : ℝ) * (36 / (n : ℝ)) ^ k := by gcongr
      _ ≤ ((n : ℝ) ^ k / (k.factorial : ℝ)) * (36 / (n : ℝ)) ^ k := by gcongr
      _ = (36 : ℝ) ^ k / (k.factorial : ℝ) := hcancel
      _ ≤ (36 : ℝ) ^ 72 * (1 / 2 : ℝ) ^ (k - 72) := pow_div_factorial_le_half hk72
      _ ≤ (36 : ℝ) ^ 72 * (1 / (n : ℝ) ^ 2) := by gcongr
      _ = (36 : ℝ) ^ 72 / (n : ℝ) ^ 2 := by ring
  calc (SimpleGraph.binomialRandom (Fin n) p) (badDeg n)
      ≤ (SimpleGraph.binomialRandom (Fin n) p)
          (⋃ v : Fin n,
            {G : SimpleGraph (Fin n) |
              letI := Classical.decRel G.Adj
              k ≤ (G.edgeFinset ∩ (allEdges n).filter (fun e => v ∈ e)).card}) :=
        measure_mono hsub
    _ ≤ ∑ v : Fin n,
          (SimpleGraph.binomialRandom (Fin n) p)
            {G : SimpleGraph (Fin n) |
              letI := Classical.decRel G.Adj
              k ≤ (G.edgeFinset ∩ (allEdges n).filter (fun e => v ∈ e)).card} :=
        MeasureTheory.measure_iUnion_fintype_le _ _
    _ ≤ ∑ _v : Fin n, ENNReal.ofReal ((36 : ℝ) ^ 72 / (n : ℝ) ^ 2) :=
        Finset.sum_le_sum fun v _ => hterm v
    _ = (n : ℝ≥0∞) * ENNReal.ofReal ((36 : ℝ) ^ 72 / (n : ℝ) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ENNReal.ofReal ((36 : ℝ) ^ 72 / (n : ℝ)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
        congr 1
        have hn_ne : (n : ℝ) ≠ 0 := by positivity
        field_simp

private def badFew (n : ℕ) : Set (SimpleGraph (Fin n)) :=
  {G | letI := Classical.decRel G.Adj; G.edgeFinset.card < 8 * n}

private lemma measure_badFew_le {n : ℕ} (hn : 100 ≤ n) :
    (SimpleGraph.binomialRandom (Fin n) (prob36 n (by omega))) (badFew n) ≤
      ENNReal.ofReal (Real.exp 9 * (1 / 2 : ℝ) ^ n) := by
  classical
  let p := prob36 n (by omega)
  let t : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹
  have hmarkov :
      t ^ (8 * n) * (SimpleGraph.binomialRandom (Fin n) p) (badFew n) ≤
      (t * (↑(unitInterval.toNNReal p) : ℝ≥0∞) +
        (↑(unitInterval.toNNReal (unitInterval.symm p)) : ℝ≥0∞)) ^ (n.choose 2) := by
    rw [← binomialRandom_edge_mgf p t, measure_eq_sum_singleton_graph, Finset.mul_sum]
    calc ∑ G ∈ Finset.univ.filter (· ∈ badFew n),
            t ^ (8 * n) * (SimpleGraph.binomialRandom (Fin n) p) {G}
        ≤ ∑ G ∈ Finset.univ.filter (· ∈ badFew n),
            t ^ G.edgeFinset.card * (SimpleGraph.binomialRandom (Fin n) p) {G} := by
          refine Finset.sum_le_sum fun G hG => ?_
          have hlt : G.edgeFinset.card < 8 * n := (Finset.mem_filter.mp hG).2
          have hpow : t ^ (8 * n) ≤ t ^ G.edgeFinset.card := by
            dsimp [t]
            rw [← ENNReal.inv_pow, ← ENNReal.inv_pow, ENNReal.inv_le_inv]
            exact pow_le_pow_right₀ one_le_two (le_of_lt hlt)
          gcongr
      _ ≤ ∑ G : SimpleGraph (Fin n),
            t ^ G.edgeFinset.card * (SimpleGraph.binomialRandom (Fin n) p) {G} :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => bot_le
  have hmul :
      (SimpleGraph.binomialRandom (Fin n) p) (badFew n) ≤
      (2 : ℝ≥0∞) ^ (8 * n) *
        (t * (↑(unitInterval.toNNReal p) : ℝ≥0∞) +
          (↑(unitInterval.toNNReal (unitInterval.symm p)) : ℝ≥0∞)) ^ (n.choose 2) := by
    have h2 : (2 : ℝ≥0∞) ^ (8 * n) * t ^ (8 * n) = 1 := by
      rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
    calc (SimpleGraph.binomialRandom (Fin n) p) (badFew n)
        = (2 : ℝ≥0∞) ^ (8 * n) * (t ^ (8 * n) * (SimpleGraph.binomialRandom (Fin n) p) (badFew n)) := by
          rw [← mul_assoc, h2, one_mul]
      _ ≤ (2 : ℝ≥0∞) ^ (8 * n) *
            (t * (↑(unitInterval.toNNReal p) : ℝ≥0∞) +
              (↑(unitInterval.toNNReal (unitInterval.symm p)) : ℝ≥0∞)) ^ (n.choose 2) := by
          gcongr
  refine hmul.trans ?_
  have hbase :
      t * (↑(unitInterval.toNNReal p) : ℝ≥0∞) +
        (↑(unitInterval.toNNReal (unitInterval.symm p)) : ℝ≥0∞) =
      ENNReal.ofReal (1 - 18 / (n : ℝ)) := by
    rw [toNNReal_prob36 (by omega), toNNReal_symm_prob36 (by omega)]
    have ht_eq : t = ENNReal.ofReal (1 / 2 : ℝ) := by
      dsimp [t]
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    rw [ht_eq, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by
        have h1 : 36 / (n : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : 36 ≤ n))
        linarith)]
    congr 1
    ring
  rw [hbase, ← ENNReal.ofReal_pow (by
    have h1 : 18 / (n : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : 18 ≤ n))
    linarith)]
  have h2pow : (2 : ℝ≥0∞) ^ (8 * n) = ENNReal.ofReal ((2 : ℝ) ^ (8 * n)) := by
    rw [ENNReal.ofReal_pow (by norm_num)]
    norm_num
  rw [h2pow, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hnn : 0 ≤ 1 - 18 / (n : ℝ) := by
    have h1 : 18 / (n : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : 18 ≤ n))
    linarith
  have hexp1 : (1 - 18 / (n : ℝ)) ^ (n.choose 2) ≤
      Real.exp (-(18 / (n : ℝ)) * (n.choose 2 : ℝ)) := by
    calc (1 - 18 / (n : ℝ)) ^ (n.choose 2)
        ≤ (Real.exp (-(18 / (n : ℝ)))) ^ (n.choose 2) := by
          apply pow_le_pow_left₀ hnn
          have := Real.add_one_le_exp (-(18 / (n : ℝ)))
          linarith
      _ = Real.exp ((n.choose 2 : ℝ) * -(18 / (n : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-(18 / (n : ℝ)) * (n.choose 2 : ℝ)) := by ring_nf
  have hch : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hdiv : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
    rw [Nat.cast_div hdiv (by norm_num), Nat.cast_mul, hsub]
    norm_num
  have hexp_eq : -(18 / (n : ℝ)) * (n.choose 2 : ℝ) = 9 + (n : ℝ) * (-9) := by
    rw [hch]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have h2le : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have heneg : Real.exp (-9 : ℝ) ≤ (1 / 2 : ℝ) ^ 9 := by
    rw [show (-9 : ℝ) = -((9 : ℕ) * (1 : ℝ)) by norm_num, Real.exp_neg, Real.exp_nat_mul,
      one_div, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) h2le 9)
  calc (2 : ℝ) ^ (8 * n) * (1 - 18 / (n : ℝ)) ^ (n.choose 2)
      ≤ (2 : ℝ) ^ (8 * n) * Real.exp (-(18 / (n : ℝ)) * (n.choose 2 : ℝ)) := by gcongr
    _ = (2 : ℝ) ^ (8 * n) * (Real.exp 9 * (Real.exp (-9 : ℝ)) ^ n) := by
        rw [hexp_eq, Real.exp_add, Real.exp_nat_mul]
    _ ≤ (2 : ℝ) ^ (8 * n) * (Real.exp 9 * ((1 / 2 : ℝ) ^ 9) ^ n) := by gcongr
    _ = Real.exp 9 * (1 / 2 : ℝ) ^ n := by
        rw [pow_mul (2 : ℝ) 8 n]
        have h9 : (2 : ℝ) ^ 8 * (1 / 2 : ℝ) ^ 9 = 1 / 2 := by norm_num
        calc ((2 : ℝ) ^ 8) ^ n * (Real.exp 9 * ((1 / 2 : ℝ) ^ 9) ^ n)
            = Real.exp 9 * (((2 : ℝ) ^ 8 * (1 / 2 : ℝ) ^ 9) ^ n) := by
              rw [mul_pow]; ring
          _ = Real.exp 9 * (1 / 2 : ℝ) ^ n := by rw [h9]

private def badCut (n : ℕ) : Set (SimpleGraph (Fin n)) :=
  {G | ∃ S : Finset (Fin n), n / 6 ≤ S.card ∧ S.card ≤ 5 * n / 6 ∧
    ∀ u ∈ S, ∀ v ∉ S, ¬ G.Adj u v}

private lemma measure_badCut_le {n : ℕ} (hn : 100 ≤ n) :
    (SimpleGraph.binomialRandom (Fin n) (prob36 n (by omega))) (badCut n) ≤
      ENNReal.ofReal ((1 / 8 : ℝ) ^ n) := by
  classical
  let p := prob36 n (by omega)
  let cutF : Finset (Fin n) → Finset (Sym2 (Fin n)) :=
    fun S => (S ×ˢ Sᶜ).image (fun q => s(q.1, q.2))
  have hcut_sub : ∀ S : Finset (Fin n), cutF S ⊆ allEdges n := by
    intro S e he
    rcases Finset.mem_image.mp he with ⟨⟨u, v⟩, huv, rfl⟩
    rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
    rw [mem_allEdges, Sym2.mk_isDiag_iff]
    intro h
    exact (Finset.mem_compl.mp hv) (h ▸ hu)
  have hcut_card : ∀ S : Finset (Fin n), (cutF S).card = S.card * (n - S.card) := by
    intro S
    have hinj : Set.InjOn (fun q : Fin n × Fin n => s(q.1, q.2)) (S ×ˢ Sᶜ : Finset (Fin n × Fin n)) := by
      rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
      rcases Finset.mem_product.mp h₁ with ⟨hu₁, hv₁⟩
      rcases Finset.mem_product.mp h₂ with ⟨hu₂, hv₂⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd hu₁ (Finset.mem_compl.mp hv₂)
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_compl, Fintype.card_fin]
  let goodS : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun S : Finset (Fin n) => n / 6 ≤ S.card ∧ S.card ≤ 5 * n / 6)
  have hsub : badCut n ⊆ ⋃ S ∈ goodS,
      {G : SimpleGraph (Fin n) | Disjoint (cutF S : Set (Sym2 (Fin n))) G.edgeSet} := by
    intro G ⟨S, hlo, hhi, hno⟩
    refine Set.mem_iUnion₂.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo, hhi⟩, ?_⟩
    change Disjoint (cutF S : Set (Sym2 (Fin n))) G.edgeSet
    rw [Set.disjoint_left]
    intro e he heG
    rcases Finset.mem_image.mp (Finset.mem_coe.mp he) with ⟨⟨u, v⟩, huv, rfl⟩
    rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
    exact hno u hu v (Finset.mem_compl.mp hv) heG
  have hterm : ∀ S ∈ goodS,
      (SimpleGraph.binomialRandom (Fin n) p)
        {G : SimpleGraph (Fin n) | Disjoint (cutF S : Set (Sym2 (Fin n))) G.edgeSet} ≤
      ENNReal.ofReal ((1 / 16 : ℝ) ^ n) := by
    intro S hS
    rcases (Finset.mem_filter.mp hS).2 with ⟨hlo, hhi⟩
    rw [binomialRandom_disjoint_edges p (cutF S) (hcut_sub S), hcut_card S,
      toNNReal_symm_prob36 (by omega), ← ENNReal.ofReal_pow (by
        have h1 : 36 / (n : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : 36 ≤ n))
        linarith)]
    apply ENNReal.ofReal_le_ofReal
    have hprod_ge : n ^ 2 ≤ 9 * (S.card * (n - S.card)) := by
      have hs1 : n - 5 ≤ 6 * S.card := by omega
      have hs2 : 6 * S.card ≤ 5 * n := by omega
      have hs3 : S.card ≤ n := by omega
      have ha : (n : ℤ) - 5 ≤ 6 * (S.card : ℤ) := by omega
      have hb : 6 * (S.card : ℤ) ≤ 5 * (n : ℤ) := by omega
      have hzn : (100 : ℤ) ≤ (n : ℤ) := by omega
      have hz : (n : ℤ) ^ 2 ≤ 9 * ((S.card : ℤ) * ((n : ℤ) - (S.card : ℤ))) := by nlinarith
      zify [hs3]
      linarith
    have hnn : 0 ≤ 1 - 36 / (n : ℝ) := by
      have h1 : 36 / (n : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : 36 ≤ n))
      linarith
    have hreal_ge : 4 * (n : ℝ) ≤ (36 / (n : ℝ)) * ((S.card * (n - S.card) : ℕ) : ℝ) := by
      have h1 : ((n : ℝ) ^ 2) ≤ 9 * ((S.card * (n - S.card) : ℕ) : ℝ) := by exact_mod_cast hprod_ge
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have : (36 / (n : ℝ)) * ((S.card * (n - S.card) : ℕ) : ℝ) =
          (4 / (n : ℝ)) * (9 * ((S.card * (n - S.card) : ℕ) : ℝ)) := by ring
      rw [this]
      calc 4 * (n : ℝ) = (4 / (n : ℝ)) * (n : ℝ) ^ 2 := by field_simp
        _ ≤ (4 / (n : ℝ)) * (9 * ((S.card * (n - S.card) : ℕ) : ℝ)) := by gcongr
    have h2le : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have he4 : Real.exp (-4 : ℝ) ≤ 1 / 16 := by
      rw [show (-4 : ℝ) = -((4 : ℕ) * (1 : ℝ)) by norm_num, Real.exp_neg, Real.exp_nat_mul]
      have h16 : (16 : ℝ) ≤ (Real.exp 1) ^ 4 := by
        calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
          _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2le 4
      rw [one_div]
      exact inv_anti₀ (by norm_num) h16
    calc (1 - 36 / (n : ℝ)) ^ (S.card * (n - S.card))
        ≤ (Real.exp (-(36 / (n : ℝ)))) ^ (S.card * (n - S.card)) := by
          apply pow_le_pow_left₀ hnn
          have := Real.add_one_le_exp (-(36 / (n : ℝ)))
          linarith
      _ = Real.exp (-((36 / (n : ℝ)) * ((S.card * (n - S.card) : ℕ) : ℝ))) := by
          rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-(4 * (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (-4 : ℝ)) ^ n := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ (1 / 16 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) he4 n
  calc (SimpleGraph.binomialRandom (Fin n) p) (badCut n)
      ≤ (SimpleGraph.binomialRandom (Fin n) p)
          (⋃ S ∈ goodS,
            {G : SimpleGraph (Fin n) | Disjoint (cutF S : Set (Sym2 (Fin n))) G.edgeSet}) :=
        measure_mono hsub
    _ ≤ ∑ S ∈ goodS,
          (SimpleGraph.binomialRandom (Fin n) p)
            {G : SimpleGraph (Fin n) | Disjoint (cutF S : Set (Sym2 (Fin n))) G.edgeSet} :=
        MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ _S ∈ goodS, ENNReal.ofReal ((1 / 16 : ℝ) ^ n) := Finset.sum_le_sum hterm
    _ = (goodS.card : ℝ≥0∞) * ENNReal.ofReal ((1 / 16 : ℝ) ^ n) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 ^ n : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((1 / 16 : ℝ) ^ n) := by
        have hc : goodS.card ≤ 2 ^ n := by
          calc goodS.card ≤ (Finset.univ : Finset (Finset (Fin n))).card :=
                Finset.card_le_card (Finset.filter_subset _ _)
            _ = 2 ^ n := by simp
        gcongr
    _ = ENNReal.ofReal ((1 / 8 : ℝ) ^ n) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        push_cast
        rw [← mul_pow]
        norm_num

private def edgesIn {n : ℕ} (T : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  (allEdges n).filter (fun e => ∀ v ∈ e, v ∈ T)

private lemma card_edgesIn_le {n : ℕ} (T : Finset (Fin n)) :
    (edgesIn T).card ≤ T.card.choose 2 := by
  classical
  let f : Sym2 T → Sym2 (Fin n) := Sym2.map Subtype.val
  have hsub : edgesIn T ⊆ ((⊤ : SimpleGraph T).edgeFinset).image f := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨hnd, hT⟩
    induction e using Sym2.ind with
    | _ a b =>
      have ha : a ∈ T := hT a (Sym2.mem_mk_left a b)
      have hb : b ∈ T := hT b (Sym2.mem_mk_right a b)
      have hne : a ≠ b := by
        rw [mem_allEdges, Sym2.mk_isDiag_iff] at hnd
        exact hnd
      refine Finset.mem_image.mpr ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
      rw [SimpleGraph.mem_edgeFinset]
      change (⟨a, ha⟩ : T) ≠ ⟨b, hb⟩
      intro h
      exact hne (congrArg Subtype.val h)
  calc (edgesIn T).card
      ≤ (((⊤ : SimpleGraph T).edgeFinset).image f).card := Finset.card_le_card hsub
    _ ≤ ((⊤ : SimpleGraph T).edgeFinset).card := Finset.card_image_le
    _ = (Fintype.card T).choose 2 := SimpleGraph.card_edgeFinset_top_eq_card_choose_two
    _ = T.card.choose 2 := by rw [Fintype.card_coe]

private def badDense (n : ℕ) : Set (SimpleGraph (Fin n)) :=
  {G | letI := Classical.decRel G.Adj
    ∃ T : Finset (Fin n), T.card ≤ n / 6 ∧ 6 * n ≤ (G.edgeFinset ∩ edgesIn T).card}

private lemma measure_badDense_le {n : ℕ} (hn : 100 ≤ n) :
    (SimpleGraph.binomialRandom (Fin n) (prob36 n (by omega))) (badDense n) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
  classical
  let p := prob36 n (by omega)
  let smallT : Finset (Finset (Fin n)) := Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ n / 6)
  have hsub : badDense n ⊆ ⋃ T ∈ smallT,
      {G : SimpleGraph (Fin n) |
        letI := Classical.decRel G.Adj
        6 * n ≤ (G.edgeFinset ∩ edgesIn T).card} := by
    intro G ⟨T, hTcard, hTe⟩
    exact Set.mem_iUnion₂.mpr ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTcard⟩, hTe⟩
  have hterm : ∀ T ∈ smallT,
      (SimpleGraph.binomialRandom (Fin n) p)
        {G : SimpleGraph (Fin n) |
          letI := Classical.decRel G.Adj
          6 * n ≤ (G.edgeFinset ∩ edgesIn T).card} ≤
      ENNReal.ofReal ((1 / 4 : ℝ) ^ (6 * n)) := by
    intro T hT
    have hTle : T.card ≤ n / 6 := (Finset.mem_filter.mp hT).2
    have h1 := binomialRandom_upper_tail p (edgesIn T) (Finset.filter_subset _ _) (6 * n)
    refine h1.trans ?_
    rw [toNNReal_prob36 (by omega), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hm : 1 ≤ 6 * n := by omega
    have h2 := choose_mul_pow_le_exp (N := (edgesIn T).card) hm (x := 36 / (n : ℝ)) (by positivity)
    refine h2.trans ?_
    apply pow_le_pow_left₀ (by positivity)
    have hcard_real : ((edgesIn T).card : ℝ) ≤ (n : ℝ) ^ 2 / 72 := by
      have hle1 : ((edgesIn T).card : ℝ) ≤ (T.card.choose 2 : ℝ) := by
        exact_mod_cast card_edgesIn_le T
      have hle2 : (T.card.choose 2 : ℝ) ≤ (T.card : ℝ) ^ 2 / 2 := by
        have hch := Nat.choose_le_pow_div (α := ℝ) 2 T.card
        simpa using hch
      have hTreal : (T.card : ℝ) ≤ (n : ℝ) / 6 := by
        have h6 : 6 * T.card ≤ n := by omega
        have h6' : (6 : ℝ) * (T.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast h6
        linarith
      calc ((edgesIn T).card : ℝ) ≤ (T.card : ℝ) ^ 2 / 2 := hle1.trans hle2
        _ ≤ ((n : ℝ) / 6) ^ 2 / 2 := by gcongr
        _ = (n : ℝ) ^ 2 / 72 := by ring
    have he3 : Real.exp 1 ≤ 3 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    calc Real.exp 1 * ((edgesIn T).card : ℝ) * (36 / (n : ℝ)) / ((6 * n : ℕ) : ℝ)
        ≤ 3 * ((n : ℝ) ^ 2 / 72) * (36 / (n : ℝ)) / ((6 * n : ℕ) : ℝ) := by gcongr
      _ = 1 / 4 := by
          push_cast
          field_simp
          ring
  calc (SimpleGraph.binomialRandom (Fin n) p) (badDense n)
      ≤ (SimpleGraph.binomialRandom (Fin n) p)
          (⋃ T ∈ smallT,
            {G : SimpleGraph (Fin n) |
              letI := Classical.decRel G.Adj
              6 * n ≤ (G.edgeFinset ∩ edgesIn T).card}) :=
        measure_mono hsub
    _ ≤ ∑ T ∈ smallT,
          (SimpleGraph.binomialRandom (Fin n) p)
            {G : SimpleGraph (Fin n) |
              letI := Classical.decRel G.Adj
              6 * n ≤ (G.edgeFinset ∩ edgesIn T).card} :=
        MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ _T ∈ smallT, ENNReal.ofReal ((1 / 4 : ℝ) ^ (6 * n)) := Finset.sum_le_sum hterm
    _ = (smallT.card : ℝ≥0∞) * ENNReal.ofReal ((1 / 4 : ℝ) ^ (6 * n)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 ^ n : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((1 / 4 : ℝ) ^ (6 * n)) := by
        have hc : smallT.card ≤ 2 ^ n := by
          calc smallT.card ≤ (Finset.univ : Finset (Finset (Fin n))).card :=
                Finset.card_le_card (Finset.filter_subset _ _)
            _ = 2 ^ n := by simp
        gcongr
    _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        push_cast
        rw [pow_mul (1 / 4 : ℝ) 6 n, ← mul_pow]
        apply pow_le_pow_left₀ (by positivity)
        norm_num

private noncomputable def ballSet {n : ℕ} (G : SimpleGraph (Fin n)) (v₀ : Fin n) (K : ℕ) :
    Finset (Fin n) :=
  letI := Classical.decPred (fun u : Fin n => ∃ p : G.Walk v₀ u, p.length ≤ K)
  Finset.univ.filter (fun u : Fin n => ∃ p : G.Walk v₀ u, p.length ≤ K)

private noncomputable def allowEdges {n : ℕ} (G₁ : SimpleGraph (Fin n)) (K : ℕ)
    (h : Fin n → Option (Fin n)) : Finset (Sym2 (Fin n)) :=
  (Finset.univ.biUnion fun u : Fin n =>
    match h u with
    | none => ∅
    | some w₁ =>
      (ballSet G₁ w₁ K).biUnion fun w₂ =>
        (Finset.univ.filter fun v : Fin n => h v = some w₂).image fun v => s(u, v)) ∩
    allEdges n

private lemma allowEdges_subset_allEdges {n : ℕ} (G₁ : SimpleGraph (Fin n)) (K : ℕ)
    (h : Fin n → Option (Fin n)) :
    allowEdges G₁ K h ⊆ allEdges n :=
  Finset.inter_subset_right

private lemma card_allowEdges_le {n : ℕ} (G₁ : SimpleGraph (Fin n)) [DecidableRel G₁.Adj]
    (K R Δ : ℕ) (hΔ : ∀ v, G₁.degree v ≤ Δ) (h : Fin n → Option (Fin n))
    (hfib : ∀ w : Fin n, (Finset.univ.filter (fun u : Fin n => h u = some w)).card ≤ (Δ + 1) ^ R) :
    (allowEdges G₁ K h).card ≤ n * (Δ + 1) ^ (K + R) := by
  classical
  have h1 : (allowEdges G₁ K h).card ≤
      (Finset.univ.biUnion fun u : Fin n =>
        match h u with
        | none => (∅ : Finset (Sym2 (Fin n)))
        | some w₁ =>
          (ballSet G₁ w₁ K).biUnion fun w₂ =>
            (Finset.univ.filter fun v : Fin n => h v = some w₂).image fun v => s(u, v)).card :=
    Finset.card_le_card Finset.inter_subset_left
  refine h1.trans ?_
  calc _ ≤ ∑ u : Fin n,
          (match h u with
          | none => (∅ : Finset (Sym2 (Fin n)))
          | some w₁ =>
            (ballSet G₁ w₁ K).biUnion fun w₂ =>
              (Finset.univ.filter fun v : Fin n => h v = some w₂).image fun v => s(u, v)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _u : Fin n, (Δ + 1) ^ (K + R) := by
        refine Finset.sum_le_sum fun u _ => ?_
        cases h u with
        | none => simp
        | some w₁ =>
          dsimp
          calc ((ballSet G₁ w₁ K).biUnion fun w₂ =>
                (Finset.univ.filter fun v : Fin n => h v = some w₂).image fun v => s(u, v)).card
              ≤ ∑ w₂ ∈ ballSet G₁ w₁ K,
                  ((Finset.univ.filter fun v : Fin n => h v = some w₂).image fun v => s(u, v)).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _w₂ ∈ ballSet G₁ w₁ K, (Δ + 1) ^ R := by
                refine Finset.sum_le_sum fun w₂ _ => ?_
                exact (Finset.card_image_le).trans (hfib w₂)
            _ = (ballSet G₁ w₁ K).card * (Δ + 1) ^ R := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ (Δ + 1) ^ K * (Δ + 1) ^ R :=
                Nat.mul_le_mul_right _ (ball_card_le G₁ Δ hΔ w₁ K)
            _ = (Δ + 1) ^ (K + R) := (pow_add _ _ _).symm
    _ = n * (Δ + 1) ^ (K + R) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private def badMapSlice {n : ℕ} (K R : ℕ) (G₁ : SimpleGraph (Fin n)) :
    Set (SimpleGraph (Fin n)) :=
  {G₂ | letI := Classical.decRel G₂.Adj
    ∃ h : Fin n → Option (Fin n),
      (∀ w : Fin n, (Finset.univ.filter (fun u : Fin n => h u = some w)).card ≤
        (deltaBound n + 1) ^ R) ∧
      2 * n ≤ (G₂.edgeFinset ∩ allowEdges G₁ K h).card}

private lemma measure_badMapSlice_le {n : ℕ} (hn : 100 ≤ n) (K R : ℕ)
    (G₁ : SimpleGraph (Fin n)) [DecidableRel G₁.Adj]
    (hΔ : ∀ v, G₁.degree v ≤ deltaBound n) :
    (SimpleGraph.binomialRandom (Fin n) (prob36 n (by omega))) (badMapSlice K R G₁) ≤
      ENNReal.ofReal ((5832 * ((deltaBound n + 1 : ℝ) ^ (2 * (K + R))) / (n : ℝ)) ^ n) := by
  classical
  let p := prob36 n (by omega)
  let Hset : Finset (Fin n → Option (Fin n)) :=
    Finset.univ.filter (fun h : Fin n → Option (Fin n) =>
      ∀ w : Fin n, (Finset.univ.filter (fun u : Fin n => h u = some w)).card ≤
        (deltaBound n + 1) ^ R)
  have hsub : badMapSlice K R G₁ ⊆ ⋃ h ∈ Hset,
      {G₂ : SimpleGraph (Fin n) |
        letI := Classical.decRel G₂.Adj
        2 * n ≤ (G₂.edgeFinset ∩ allowEdges G₁ K h).card} := by
    intro G₂ ⟨h, hfib, hcard⟩
    exact Set.mem_iUnion₂.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfib⟩, hcard⟩
  have hterm : ∀ h ∈ Hset,
      (SimpleGraph.binomialRandom (Fin n) p)
        {G₂ : SimpleGraph (Fin n) |
          letI := Classical.decRel G₂.Adj
          2 * n ≤ (G₂.edgeFinset ∩ allowEdges G₁ K h).card} ≤
      ENNReal.ofReal ((54 * ((deltaBound n + 1 : ℝ) ^ (K + R)) / (n : ℝ)) ^ (2 * n)) := by
    intro h hh
    have hfib := (Finset.mem_filter.mp hh).2
    have h1 := binomialRandom_upper_tail p (allowEdges G₁ K h)
      (allowEdges_subset_allEdges G₁ K h) (2 * n)
    refine h1.trans ?_
    rw [toNNReal_prob36 (by omega), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have h2 := choose_mul_pow_le_exp (N := (allowEdges G₁ K h).card) (m := 2 * n) (by omega)
      (x := 36 / (n : ℝ)) (by positivity)
    refine h2.trans ?_
    apply pow_le_pow_left₀ (by positivity)
    have hcard : ((allowEdges G₁ K h).card : ℝ) ≤ (n : ℝ) * ((deltaBound n + 1 : ℝ) ^ (K + R)) := by
      exact_mod_cast card_allowEdges_le G₁ K R (deltaBound n) hΔ h hfib
    have he3 : Real.exp 1 ≤ 3 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    calc Real.exp 1 * ((allowEdges G₁ K h).card : ℝ) * (36 / (n : ℝ)) / ((2 * n : ℕ) : ℝ)
        ≤ 3 * ((n : ℝ) * ((deltaBound n + 1 : ℝ) ^ (K + R))) * (36 / (n : ℝ)) / ((2 * n : ℕ) : ℝ) := by
          gcongr
      _ = 54 * ((deltaBound n + 1 : ℝ) ^ (K + R)) / (n : ℝ) := by
          push_cast
          field_simp
          ring
  calc (SimpleGraph.binomialRandom (Fin n) p) (badMapSlice K R G₁)
      ≤ (SimpleGraph.binomialRandom (Fin n) p)
          (⋃ h ∈ Hset,
            {G₂ : SimpleGraph (Fin n) |
              letI := Classical.decRel G₂.Adj
              2 * n ≤ (G₂.edgeFinset ∩ allowEdges G₁ K h).card}) :=
        measure_mono hsub
    _ ≤ ∑ h ∈ Hset,
          (SimpleGraph.binomialRandom (Fin n) p)
            {G₂ : SimpleGraph (Fin n) |
              letI := Classical.decRel G₂.Adj
              2 * n ≤ (G₂.edgeFinset ∩ allowEdges G₁ K h).card} :=
        MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ _h ∈ Hset,
          ENNReal.ofReal ((54 * ((deltaBound n + 1 : ℝ) ^ (K + R)) / (n : ℝ)) ^ (2 * n)) :=
        Finset.sum_le_sum hterm
    _ = (Hset.card : ℝ≥0∞) *
          ENNReal.ofReal ((54 * ((deltaBound n + 1 : ℝ) ^ (K + R)) / (n : ℝ)) ^ (2 * n)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((2 * n) ^ n : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal ((54 * ((deltaBound n + 1 : ℝ) ^ (K + R)) / (n : ℝ)) ^ (2 * n)) := by
        have hc : Hset.card ≤ (2 * n) ^ n := by
          calc Hset.card ≤ (Finset.univ : Finset (Fin n → Option (Fin n))).card :=
                Finset.card_le_card (Finset.filter_subset _ _)
            _ = (n + 1) ^ n := by simp [Fintype.card_option, Fintype.card_fin]
            _ ≤ (2 * n) ^ n := Nat.pow_le_pow_left (by omega) n
        gcongr
    _ = ENNReal.ofReal ((5832 * ((deltaBound n + 1 : ℝ) ^ (2 * (K + R))) / (n : ℝ)) ^ n) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        push_cast
        rw [pow_mul _ 2 n, ← mul_pow]
        congr 1
        have hn_ne : (n : ℝ) ≠ 0 := by positivity
        rw [div_pow, mul_pow, ← pow_mul, mul_comm (K + R) 2]
        field_simp
        ring

private lemma walk_induce_to_graph {n : ℕ} {G : SimpleGraph (Fin n)} {s : Set (Fin n)}
    {u v : s} (p : (G.induce s).Walk u v) :
    ∃ q : G.Walk u.1 v.1, q.length = p.length :=
  ⟨p.map (SimpleGraph.Embedding.induce s).toHom, SimpleGraph.Walk.length_map _ _⟩

private lemma giantEvent_subset_bad {n : ℕ} (hn : 100 ≤ n) {C L : ℝ} (hC : 1 ≤ C) (_hL : 0 ≤ L) :
    let K := Nat.floor (C + L)
    let R := Nat.floor (C * L)
    OMA.S_mo_145386.giantComparisonEvent n C L ⊆
      (badDeg n ×ˢ Set.univ) ∪
      (Set.univ ×ˢ badDeg n) ∪
      (Set.univ ×ˢ badFew n) ∪
      (Set.univ ×ˢ badCut n) ∪
      (Set.univ ×ˢ badDense n) ∪
      {graphs : SimpleGraph (Fin n) × SimpleGraph (Fin n) |
        graphs.1 ∉ badDeg n ∧ graphs.2 ∈ badMapSlice K R graphs.1} := by
  classical
  intro K R ⟨G₁, G₂⟩ hEv
  by_cases h1 : G₁ ∈ badDeg n
  · left; left; left; left; left; exact ⟨h1, trivial⟩
  by_cases h2 : G₂ ∈ badDeg n
  · left; left; left; left; right; exact ⟨trivial, h2⟩
  by_cases h3 : G₂ ∈ badFew n
  · left; left; left; right; exact ⟨trivial, h3⟩
  by_cases h4 : G₂ ∈ badCut n
  · left; left; right; exact ⟨trivial, h4⟩
  by_cases h5 : G₂ ∈ badDense n
  · left; right; exact ⟨trivial, h5⟩
  right
  refine ⟨h1, ?_⟩
  rcases hEv with ⟨A, B, _, huniqB, _, g, _, hg⟩
  have hdeg2 : ∀ v : Fin n, G₂.degree v ≤ deltaBound n := by
    intro v
    by_contra hlt
    exact h2 ⟨v, lt_of_not_ge hlt⟩
  have hBbig : 5 * n / 6 < B.supp.ncard := by
    by_contra hle
    have hnotall : ¬ ∀ D : G₂.ConnectedComponent, D.supp.ncard ≤ 5 * n / 6 := by
      intro hall
      exact h4 (exists_cut_of_all_components_small (by omega) G₂ hall)
    push Not at hnotall
    rcases hnotall with ⟨B₀, hB₀⟩
    have hne : B₀ ≠ B := by
      intro heq
      exact hle (heq ▸ hB₀)
    have hlt : B₀.supp.ncard < B.supp.ncard := huniqB B₀ hne
    omega
  let Bfin : Finset (Fin n) := B.supp.toFinset
  have hBfin_card : Bfin.card = B.supp.ncard := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  let T : Finset (Fin n) := Bfinᶜ
  have hT_card : T.card ≤ n / 6 := by
    have hc : T.card = n - Bfin.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    omega
  have hTe_lt : (G₂.edgeFinset ∩ edgesIn T).card < 6 * n := by
    by_contra hge
    exact h5 ⟨T, hT_card, le_of_not_gt hge⟩
  have hG2_ge : 8 * n ≤ G₂.edgeFinset.card := le_of_not_gt h3
  let h : Fin n → Option (Fin n) := fun u =>
    if hu : u ∈ B.supp then some (g ⟨u, hu⟩).val else none
  refine ⟨h, ?_, ?_⟩
  · intro w
    by_cases hne : (Finset.univ.filter (fun u : Fin n => h u = some w)).Nonempty
    · rcases hne with ⟨u₀, hu₀⟩
      have hu₀_eq : h u₀ = some w := (Finset.mem_filter.mp hu₀).2
      have hu₀B : u₀ ∈ B.supp := by
        by_contra hnot
        simp only [h, dif_neg hnot] at hu₀_eq
        cases hu₀_eq
      have hsub_ball : Finset.univ.filter (fun u : Fin n => h u = some w) ⊆
          Finset.univ.filter (fun u : Fin n => ∃ p : G₂.Walk u₀ u, p.length ≤ R) := by
        intro u hu
        have hu_eq : h u = some w := (Finset.mem_filter.mp hu).2
        have huB : u ∈ B.supp := by
          by_contra hnot
          simp only [h, dif_neg hnot] at hu_eq
          cases hu_eq
        have hg_eq : g ⟨u₀, hu₀B⟩ = g ⟨u, huB⟩ := by
          apply Subtype.ext
          simp only [h, dif_pos hu₀B, dif_pos huB, Option.some.injEq] at hu₀_eq hu_eq
          exact hu₀_eq.trans hu_eq.symm
        have hbd := (hg ⟨u₀, hu₀B⟩ ⟨u, huB⟩).1
        rw [hg_eq, SimpleGraph.dist_self] at hbd
        have hd_real : (((G₂.induce B.supp).dist ⟨u₀, hu₀B⟩ ⟨u, huB⟩ : ℕ) : ℝ) ≤ C * L := by
          have hCpos : (0 : ℝ) < C := by linarith
          have h1' : (1 / C) * (((G₂.induce B.supp).dist ⟨u₀, hu₀B⟩ ⟨u, huB⟩ : ℕ) : ℝ) ≤ L := by
            simpa using hbd
          have h2' := mul_le_mul_of_nonneg_left h1' (le_of_lt hCpos)
          have hcancel : C * ((1 / C) * (((G₂.induce B.supp).dist ⟨u₀, hu₀B⟩ ⟨u, huB⟩ : ℕ) : ℝ)) =
              (((G₂.induce B.supp).dist ⟨u₀, hu₀B⟩ ⟨u, huB⟩ : ℕ) : ℝ) := by
            field_simp
          linarith
        have hd_le : (G₂.induce B.supp).dist ⟨u₀, hu₀B⟩ ⟨u, huB⟩ ≤ R :=
          Nat.le_floor hd_real
        have hreach : (G₂.induce B.supp).Reachable ⟨u₀, hu₀B⟩ ⟨u, huB⟩ := by
          have hr : G₂.Reachable u₀ u :=
            SimpleGraph.ConnectedComponent.eq.mp (hu₀B.trans huB.symm)
          rcases hr with ⟨p⟩
          have hpB : ∀ v ∈ p.support, v ∈ B.supp := by
            intro v hv
            have hr' : G₂.Reachable u₀ v := (p.takeUntil v hv).reachable
            exact (SimpleGraph.ConnectedComponent.eq.mpr hr').symm.trans hu₀B
          exact ⟨p.induce B.supp hpB⟩
        rcases hreach.exists_walk_length_eq_dist with ⟨p, hp⟩
        rcases walk_induce_to_graph p with ⟨q, hq⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨q, ?_⟩⟩
        rw [hq, hp]
        exact hd_le
      exact (Finset.card_le_card hsub_ball).trans (ball_card_le G₂ (deltaBound n) hdeg2 u₀ R)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  · have hedge_split : G₂.edgeFinset ⊆
        (G₂.edgeFinset ∩ allowEdges G₁ K h) ∪ (G₂.edgeFinset ∩ edgesIn T) := by
      intro e he
      have hnd : e ∈ allEdges n := edgeFinset_subset_allEdges G₂ he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G₂.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        by_cases huB : u ∈ B.supp
        · have hvB : v ∈ B.supp :=
            (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm.trans huB
          refine Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨he, ?_⟩)
          have hbd := (hg ⟨u, huB⟩ ⟨v, hvB⟩).2
          have hdist1 : (G₂.induce B.supp).dist ⟨u, huB⟩ ⟨v, hvB⟩ = 1 :=
            SimpleGraph.dist_eq_one_iff_adj.mpr hadj
          rw [hdist1] at hbd
          have hd_real : (((G₁.induce A.supp).dist (g ⟨u, huB⟩) (g ⟨v, hvB⟩) : ℕ) : ℝ) ≤ C + L := by
            simpa using hbd
          have hd_le : (G₁.induce A.supp).dist (g ⟨u, huB⟩) (g ⟨v, hvB⟩) ≤ K :=
            Nat.le_floor hd_real
          have hreach : (G₁.induce A.supp).Reachable (g ⟨u, huB⟩) (g ⟨v, hvB⟩) := by
            have hr : G₁.Reachable (g ⟨u, huB⟩).val (g ⟨v, hvB⟩).val :=
              SimpleGraph.ConnectedComponent.eq.mp ((g ⟨u, huB⟩).2.trans (g ⟨v, hvB⟩).2.symm)
            rcases hr with ⟨p⟩
            have hpA : ∀ x ∈ p.support, x ∈ A.supp := by
              intro x hx
              have hr' : G₁.Reachable (g ⟨u, huB⟩).val x := (p.takeUntil x hx).reachable
              exact (SimpleGraph.ConnectedComponent.eq.mpr hr').symm.trans (g ⟨u, huB⟩).2
            exact ⟨p.induce A.supp hpA⟩
          rcases hreach.exists_walk_length_eq_dist with ⟨p, hp⟩
          rcases walk_induce_to_graph p with ⟨q, hq⟩
          refine Finset.mem_inter.mpr ⟨?_, hnd⟩
          refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, ?_⟩
          have hu_eq : h u = some (g ⟨u, huB⟩).val := dif_pos huB
          have hv_eq : h v = some (g ⟨v, hvB⟩).val := dif_pos hvB
          rw [hu_eq]
          refine Finset.mem_biUnion.mpr ⟨(g ⟨v, hvB⟩).val, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨q, ?_⟩⟩
            rw [hq, hp]
            exact hd_le
          · exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_eq⟩, rfl⟩
        · have hvB : v ∉ B.supp := fun hv =>
            huB ((SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).symm.trans hv)
          refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨he, ?_⟩)
          refine Finset.mem_filter.mpr ⟨hnd, ?_⟩
          intro x hx
          rcases Sym2.mem_iff.mp hx with rfl | rfl
          · exact Finset.mem_compl.mpr (by simpa [Bfin] using huB)
          · exact Finset.mem_compl.mpr (by simpa [Bfin] using hvB)
    have hsum_card : G₂.edgeFinset.card ≤
        (G₂.edgeFinset ∩ allowEdges G₁ K h).card + (G₂.edgeFinset ∩ edgesIn T).card :=
      (Finset.card_le_card hedge_split).trans (Finset.card_union_le _ _)
    change 2 * n ≤ (G₂.edgeFinset ∩ allowEdges G₁ K h).card
    omega

private lemma tendsto_badMap_bound (M : ℕ) :
    Filter.Tendsto
      (fun n : ℕ => ENNReal.ofReal ((5832 * ((deltaBound n + 1 : ℝ) ^ M) / (n : ℝ)) ^ n))
      Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun k : ℕ => ((k : ℝ) ^ M) / (2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt M (by norm_num : (1 : ℝ) < 2)
  have hev_k : ∀ᶠ k : ℕ in Filter.atTop,
      5832 * ((2 * (k : ℝ) + 101) ^ M) / (2 : ℝ) ^ k ≤ 1 / 2 := by
    have hconst : Filter.Tendsto
        (fun k : ℕ => (5832 * (103 : ℝ) ^ M) * (((k : ℝ) ^ M) / (2 : ℝ) ^ k))
        Filter.atTop (nhds 0) := by
      simpa using hlog.const_mul (5832 * (103 : ℝ) ^ M)
    have hlt := (Filter.Tendsto.eventually_lt hconst tendsto_const_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hlt, Filter.eventually_ge_atTop 1] with k hk hk1
    have hk_le : 2 * (k : ℝ) + 101 ≤ 103 * (k : ℝ) := by
      have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith
    calc 5832 * ((2 * (k : ℝ) + 101) ^ M) / (2 : ℝ) ^ k
        ≤ 5832 * ((103 * (k : ℝ)) ^ M) / (2 : ℝ) ^ k := by gcongr
      _ = (5832 * (103 : ℝ) ^ M) * (((k : ℝ) ^ M) / (2 : ℝ) ^ k) := by rw [mul_pow]; ring
      _ ≤ 1 / 2 := le_of_lt hk
  rcases Filter.eventually_atTop.mp hev_k with ⟨K₀, hK₀⟩
  have hhalf_tendsto : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ n))
      Filter.atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhalf_tendsto
    (Filter.Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [Filter.eventually_ge_atTop (max 2 (2 ^ K₀))] with n hn
  apply ENNReal.ofReal_le_ofReal
  apply pow_le_pow_left₀ (by positivity)
  have hlog_ge : K₀ ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by decide) ((le_max_right 2 (2 ^ K₀)).trans hn)
  have hpow_le : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hbase := hK₀ (Nat.log 2 n) hlog_ge
  have hdelta : (deltaBound n + 1 : ℝ) = 2 * (Nat.log 2 n : ℝ) + 101 := by
    dsimp [deltaBound]
    push_cast
    ring
  rw [hdelta]
  calc 5832 * ((2 * (Nat.log 2 n : ℝ) + 101) ^ M) / (n : ℝ)
      ≤ 5832 * ((2 * (Nat.log 2 n : ℝ) + 101) ^ M) / (2 : ℝ) ^ (Nat.log 2 n) := by gcongr
    _ ≤ 1 / 2 := hbase

private lemma prob_tendsto_zero (C L : ℝ) (hC : 1 ≤ C) (hL : 0 ≤ L) :
    Filter.Tendsto (OMA.S_mo_145386.giantComparisonProbability 36 C L) Filter.atTop (nhds 0) := by
  let K := Nat.floor (C + L)
  let R := Nat.floor (C * L)
  let ub : ℕ → ℝ≥0∞ := fun n =>
    ENNReal.ofReal ((36 : ℝ) ^ 72 / (n : ℝ)) +
    ENNReal.ofReal ((36 : ℝ) ^ 72 / (n : ℝ)) +
    ENNReal.ofReal (Real.exp 9 * (1 / 2 : ℝ) ^ n) +
    ENNReal.ofReal ((1 / 8 : ℝ) ^ n) +
    ENNReal.ofReal ((1 / 2 : ℝ) ^ n) +
    ENNReal.ofReal ((5832 * ((deltaBound n + 1 : ℝ) ^ (2 * (K + R))) / (n : ℝ)) ^ n)
  have hub_tendsto : Filter.Tendsto ub Filter.atTop (nhds 0) := by
    have hdeg : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal ((36 : ℝ) ^ 72 / (n : ℝ)))
        Filter.atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hfew : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp 9 * (1 / 2 : ℝ) ^ n))
        Filter.atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      have h1 : Filter.Tendsto (fun n : ℕ => Real.exp 9 * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (Real.exp 9)
      exact (ENNReal.continuous_ofReal.tendsto 0).comp h1
    have hcut : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal ((1 / 8 : ℝ) ^ n))
        Filter.atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    have hdense : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ n))
        Filter.atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    have hmap := tendsto_badMap_bound (2 * (K + R))
    simpa [ub] using ((((hdeg.add hdeg).add hfew).add hcut).add hdense).add hmap
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_tendsto
    (Filter.Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [Filter.eventually_ge_atTop 100] with n hn
  have hcond : 0 < n ∧ (0 : ℝ) ≤ 36 ∧ (36 : ℝ) ≤ (n : ℝ) :=
    ⟨by omega, by norm_num, by exact_mod_cast (by omega : 36 ≤ n)⟩
  unfold OMA.S_mo_145386.giantComparisonProbability
  rw [dif_pos hcond]
  have hp_eq :
      (⟨36 / (n : ℝ), div_nonneg hcond.2.1 (Nat.cast_nonneg n),
        (div_le_one (Nat.cast_pos.mpr hcond.1)).mpr hcond.2.2⟩ : unitInterval) =
      prob36 n (by omega) := rfl
  rw [hp_eq]
  let law := SimpleGraph.binomialRandom (Fin n) (prob36 n (by omega))
  have : MeasurableSingletonClass (SimpleGraph (Fin n)) := ⟨measurableSet_singleton_graph⟩
  have hsub := giantEvent_subset_bad hn hC hL
  have hle1 := measure_mono (μ := law.prod law) hsub
  have hle2 :
      (law.prod law)
        ((badDeg n ×ˢ Set.univ) ∪ (Set.univ ×ˢ badDeg n) ∪ (Set.univ ×ˢ badFew n) ∪
          (Set.univ ×ˢ badCut n) ∪ (Set.univ ×ˢ badDense n) ∪
          {graphs : SimpleGraph (Fin n) × SimpleGraph (Fin n) |
            graphs.1 ∉ badDeg n ∧ graphs.2 ∈ badMapSlice K R graphs.1}) ≤
      (law.prod law) (badDeg n ×ˢ Set.univ) +
      (law.prod law) (Set.univ ×ˢ badDeg n) +
      (law.prod law) (Set.univ ×ˢ badFew n) +
      (law.prod law) (Set.univ ×ˢ badCut n) +
      (law.prod law) (Set.univ ×ˢ badDense n) +
      (law.prod law) {graphs : SimpleGraph (Fin n) × SimpleGraph (Fin n) |
        graphs.1 ∉ badDeg n ∧ graphs.2 ∈ badMapSlice K R graphs.1} := by
    calc _ ≤ _ + _ := measure_union_le _ _
      _ ≤ (_ + _) + _ := add_le_add (measure_union_le _ _) le_rfl
      _ ≤ ((_ + _) + _) + _ := add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl
      _ ≤ (((_ + _) + _) + _) + _ :=
          add_le_add (add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl) le_rfl
      _ ≤ ((((_ + _) + _) + _) + _) + _ :=
          add_le_add (add_le_add (add_le_add (add_le_add
            (measure_union_le _ _) le_rfl) le_rfl) le_rfl) le_rfl
  have hprod_left : ∀ S : Set (SimpleGraph (Fin n)), (law.prod law) (S ×ˢ Set.univ) = law S := by
    intro S
    rw [MeasureTheory.Measure.prod_prod, measure_univ, mul_one]
  have hprod_right : ∀ S : Set (SimpleGraph (Fin n)), (law.prod law) (Set.univ ×ˢ S) = law S := by
    intro S
    rw [MeasureTheory.Measure.prod_prod, measure_univ, one_mul]
  have hmap_le :
      (law.prod law) {graphs : SimpleGraph (Fin n) × SimpleGraph (Fin n) |
        graphs.1 ∉ badDeg n ∧ graphs.2 ∈ badMapSlice K R graphs.1} ≤
      ENNReal.ofReal ((5832 * ((deltaBound n + 1 : ℝ) ^ (2 * (K + R))) / (n : ℝ)) ^ n) := by
    let Smap : Set (SimpleGraph (Fin n) × SimpleGraph (Fin n)) :=
      {graphs | graphs.1 ∉ badDeg n ∧ graphs.2 ∈ badMapSlice K R graphs.1}
    have hmeas : MeasurableSet Smap := Smap.toFinite.measurableSet
    rw [MeasureTheory.Measure.prod_apply hmeas]
    have hpt : ∀ G₁ : SimpleGraph (Fin n),
        law (Prod.mk G₁ ⁻¹' Smap) ≤
          ENNReal.ofReal ((5832 * ((deltaBound n + 1 : ℝ) ^ (2 * (K + R))) / (n : ℝ)) ^ n) := by
      intro G₁
      by_cases hG₁ : G₁ ∈ badDeg n
      · have hempty : Prod.mk G₁ ⁻¹' Smap = ∅ := by
          ext G₂; simp [Smap, hG₁]
        rw [hempty, measure_empty]
        exact bot_le
      · classical
        have hdeg1 : ∀ v : Fin n, G₁.degree v ≤ deltaBound n := by
          intro v
          by_contra hlt
          exact hG₁ ⟨v, lt_of_not_ge hlt⟩
        have hslice : Prod.mk G₁ ⁻¹' Smap = badMapSlice K R G₁ := by
          ext G₂; simp [Smap, hG₁]
        rw [hslice]
        exact measure_badMapSlice_le hn K R G₁ hdeg1
    calc ∫⁻ G₁, law (Prod.mk G₁ ⁻¹' Smap) ∂law
        ≤ ∫⁻ _G₁, ENNReal.ofReal ((5832 * ((deltaBound n + 1 : ℝ) ^ (2 * (K + R))) / (n : ℝ)) ^ n) ∂law :=
          lintegral_mono hpt
      _ = ENNReal.ofReal ((5832 * ((deltaBound n + 1 : ℝ) ^ (2 * (K + R))) / (n : ℝ)) ^ n) := by
          rw [lintegral_const, measure_univ, mul_one]
  refine (hle1.trans hle2).trans ?_
  rw [hprod_left, hprod_right, hprod_right, hprod_right, hprod_right]
  dsimp [ub]
  gcongr
  · exact measure_badDeg_le hn
  · exact measure_badDeg_le hn
  · exact measure_badFew_le hn
  · exact measure_badCut_le hn
  · exact measure_badDense_le hn

end Mo145386Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_145386.main) := by
  intro hmain
  rcases hmain 36 (by norm_num) with ⟨C, L, hC, hL, htend1⟩
  have htend0 := Mo145386Disproof.prob_tendsto_zero C L hC hL
  have h10 : (1 : ℝ≥0∞) = 0 := tendsto_nhds_unique htend1 htend0
  exact one_ne_zero h10
