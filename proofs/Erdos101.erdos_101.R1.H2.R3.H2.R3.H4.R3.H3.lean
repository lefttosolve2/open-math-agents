import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R3

-- Step Erdos101.erdos_101.R1.H2.R3.H2.R3.H4.R3.H3: hypothesis H3 of reduction Erdos101.erdos_101.R1.H2.R3.H2.R3.H4.R3
-- Credit: @heftystepon123-bit

open scoped Classical in
open EuclideanGeometry Finset in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R3.H3 := by
  intro S _ A hA p hpS
  set Ap := A.filter (fun L => p ∈ L)
  let F : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (· ∈ L)).erase p
  have hFcard : ∀ L ∈ Ap, (F L).card = 3 := by
    intro L hL
    obtain ⟨hLA, hpL⟩ := mem_filter.mp hL
    have hset : ((S.filter (· ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext x; simp [and_comm]
    have h4 : (S.filter (· ∈ L)).card = 4 := by
      have h := (hA L hLA).2; rwa [← hset, Set.ncard_coe_finset] at h
    rw [card_erase_of_mem (mem_filter.mpr ⟨hpS, hpL⟩), h4]
  have hFdisj : (Ap : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint F := by
    intro L₁ hL₁ L₂ hL₂ hne
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro q hq₁ hq₂
    obtain ⟨hL₁A, hp₁⟩ := mem_filter.mp hL₁
    obtain ⟨hL₂A, hp₂⟩ := mem_filter.mp hL₂
    obtain ⟨hqp, hq₁'⟩ := mem_erase.mp hq₁
    obtain ⟨_, hq₂'⟩ := mem_erase.mp hq₂
    obtain ⟨a₁, _, b₁, _, _, e₁⟩ := (hA L₁ hL₁A).1
    obtain ⟨a₂, _, b₂, _, _, e₂⟩ := (hA L₂ hL₂A).1
    subst e₁; subst e₂
    exact hne ((affineSpan_pair_eq_of_mem_of_mem_of_ne hp₁ (mem_filter.mp hq₁').2 hqp.symm).symm.trans
      (affineSpan_pair_eq_of_mem_of_mem_of_ne hp₂ (mem_filter.mp hq₂').2 hqp.symm))
  have hFsub : Ap.biUnion F ⊆ S.erase p := fun q hq => by
    obtain ⟨_, _, hqL⟩ := mem_biUnion.mp hq
    obtain ⟨hqp, hqS⟩ := mem_erase.mp hqL
    exact mem_erase.mpr ⟨hqp, (mem_filter.mp hqS).1⟩
  have hle := card_le_card hFsub
  rw [card_biUnion hFdisj, sum_congr rfl hFcard, sum_const, smul_eq_mul, mul_comm,
    card_erase_of_mem hpS] at hle
  have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨p, hpS⟩
  omega
