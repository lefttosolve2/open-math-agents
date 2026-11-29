import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R2

-- Step Erdos101.erdos_101.R1.H1.R3.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R2.H2.R1.H2.R2
-- Credit: @heftystepon123-bit

open scoped Classical in
open EuclideanGeometry Finset in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R2.H1 := by
  intro S A hA
  have h4 : ∀ L ∈ A, (S.filter (· ∈ L)).card = 4 := fun L hL => by
    have hset : ((S.filter (· ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext x; simp [and_comm]
    have h := (hA L hL).2; rwa [← hset, Set.ncard_coe_finset] at h
  have hsum : ∑ p ∈ S, (A.filter (p ∈ ·)).card = 4 * A.card := by
    calc ∑ p ∈ S, (A.filter (p ∈ ·)).card
        = ∑ L ∈ A, (S.filter (· ∈ L)).card := by simp only [card_filter]; exact sum_comm
      _ = ∑ _ ∈ A, 4 := sum_congr rfl h4
      _ = 4 * A.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hdeg : ∀ p ∈ S, 3 * (A.filter (p ∈ ·)).card ≤ S.card - 1 := fun p hpS => by
    let Ap := A.filter (p ∈ ·)
    let F : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (· ∈ L)).erase p
    have hFdisj : (Ap : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint F := by
      intro L₁ hL₁ L₂ hL₂ hne
      dsimp only [Function.onFun]; rw [disjoint_left]
      intro q hq₁ hq₂
      obtain ⟨hL₁A, hp₁⟩ := mem_filter.mp hL₁; obtain ⟨hL₂A, hp₂⟩ := mem_filter.mp hL₂
      obtain ⟨hqp, hq₁'⟩ := mem_erase.mp hq₁; obtain ⟨_, hq₂'⟩ := mem_erase.mp hq₂
      obtain ⟨a₁, _, b₁, _, _, e₁⟩ := (hA L₁ hL₁A).1; obtain ⟨a₂, _, b₂, _, _, e₂⟩ := (hA L₂ hL₂A).1
      subst e₁; subst e₂
      exact hne ((affineSpan_pair_eq_of_mem_of_mem_of_ne hp₁ (mem_filter.mp hq₁').2 hqp.symm).symm.trans
        (affineSpan_pair_eq_of_mem_of_mem_of_ne hp₂ (mem_filter.mp hq₂').2 hqp.symm))
    have hle := card_le_card (show Ap.biUnion F ⊆ S.erase p from fun q hq => by
      obtain ⟨_, _, hqL⟩ := mem_biUnion.mp hq; obtain ⟨hqp, hqS⟩ := mem_erase.mp hqL
      exact mem_erase.mpr ⟨hqp, (mem_filter.mp hqS).1⟩)
    rw [card_biUnion hFdisj, sum_congr rfl (fun L hL => by
      obtain ⟨hLA, hpL⟩ := mem_filter.mp hL
      rw [card_erase_of_mem (mem_filter.mpr ⟨hpS, hpL⟩), h4 L hLA]),
      sum_const, smul_eq_mul, mul_comm, card_erase_of_mem hpS] at hle
    exact hle
  have h12 : 12 * A.card ≤ S.card * (S.card - 1) := by
    calc 12 * A.card = 3 * ∑ p ∈ S, (A.filter (p ∈ ·)).card := by rw [hsum]; ring
      _ = ∑ p ∈ S, 3 * (A.filter (p ∈ ·)).card := mul_sum _ _ _
      _ ≤ ∑ _ ∈ S, (S.card - 1) := sum_le_sum hdeg
      _ = S.card * (S.card - 1) := by rw [sum_const, smul_eq_mul]
  rwa [Nat.mul_sub_left_distrib, mul_one] at h12
