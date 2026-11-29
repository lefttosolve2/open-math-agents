import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2

/-! Ordered pair double counting on 4-point lines: 12 * |A| <= |S|^2 - |S|. -/

open EuclideanGeometry
open scoped Classical

private lemma affineSpan_pair_eq_of_mem {p q a b : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ line[ℝ, p, q]) (hb : b ∈ line[ℝ, p, q]) (hab : a ≠ b) :
    line[ℝ, a, b] = line[ℝ, p, q] := by
  have hle1 : line[ℝ, a, b] ≤ line[ℝ, p, q] := affineSpan_le.mpr (Set.pair_subset ha hb)
  obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp ha
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hb
  have hst : t - s ≠ 0 := by
    intro h0
    have hteq : t = s := sub_eq_zero.mp h0
    rw [hteq, hs] at ht
    exact hab ht
  have hp_mem : p ∈ line[ℝ, a, b] := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨-s / (t - s), ?_⟩
    rw [← hs, ← ht]
    simp only [AffineMap.lineMap_apply_module]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hst]
    ring
  have hq_mem : q ∈ line[ℝ, a, b] := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨(1 - s) / (t - s), ?_⟩
    rw [← hs, ← ht]
    simp only [AffineMap.lineMap_apply_module]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hst]
    ring
  have hle2 : line[ℝ, p, q] ≤ line[ℝ, a, b] := affineSpan_le.mpr (Set.pair_subset hp_mem hq_mem)
  exact le_antisymm hle1 hle2

private lemma card_filter_eq_four_of_mem_lines4 {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ EuclideanGeometry.linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have hnc : ((L : Set (EuclideanSpace ℝ (Fin 2))) ∩ (S : Set (EuclideanSpace ℝ (Fin 2)))).ncard = 4 := hL.2
  have hset : ((S.filter (fun p => p ∈ L) : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) =
      (L : Set (EuclideanSpace ℝ (Fin 2))) ∩ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x
    simp [and_comm]
  rw [← hnc, ← hset, Set.ncard_coe_finset]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2.H1 := by
  intro S A hA
  let P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) →
      Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    fun L => (S.filter (fun p => p ∈ L)).offDiag
  have hcardP : ∀ L ∈ A, (P L).card = 12 := by
    intro L hL
    dsimp only [P]
    rw [Finset.offDiag_card, card_filter_eq_four_of_mem_lines4 (hA L hL)]
  have hdisj : (A : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint P := by
    intro L₁ hL₁ L₂ hL₂ hne
    change Disjoint (P L₁) (P L₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨ha₁, hb₁, hab⟩ := Finset.mem_offDiag.mp hx₁
    obtain ⟨ha₂, hb₂, _⟩ := Finset.mem_offDiag.mp hx₂
    obtain ⟨p₁, _, q₁, _, _, rfl⟩ := (hA L₁ hL₁).1
    obtain ⟨p₂, _, q₂, _, _, rfl⟩ := (hA L₂ hL₂).1
    have h1 := affineSpan_pair_eq_of_mem (Finset.mem_filter.mp ha₁).2 (Finset.mem_filter.mp hb₁).2 hab
    have h2 := affineSpan_pair_eq_of_mem (Finset.mem_filter.mp ha₂).2 (Finset.mem_filter.mp hb₂).2 hab
    exact hne (h1.symm.trans h2)
  have hsub : A.biUnion P ⊆ S.offDiag := by
    intro x hx
    obtain ⟨L, _, hxL⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hxL
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp hb).1, hab⟩
  calc 12 * A.card
      = A.card * 12 := Nat.mul_comm _ _
    _ = ∑ L ∈ A, (P L).card := by
        rw [Finset.sum_congr rfl fun L hL => hcardP L hL, Finset.sum_const, smul_eq_mul]
    _ = (A.biUnion P).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.offDiag.card := Finset.card_le_card hsub
    _ = S.card * S.card - S.card := by rw [Finset.offDiag_card]
