import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R3

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R1.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R1.H2.R3
-- Credit: @joffewilliam
-- Horizontal four-point lines have pairwise disjoint point sets, so there are at most |S| / 4 of
-- them, which is below half of a quadratic family once |S| ≥ 1 / δ.

open EuclideanGeometry
open scoped Classical Affine

namespace OMA.ScoutLevelHalf

lemma eq_line {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L)
    (hpq : p ≠ q) : L = line[ℝ, p, q] := by
  dsimp only [linesWithPointsFor] at hL
  obtain ⟨⟨a, _, b, _, _, hab⟩, _⟩ := hL
  refine hab.symm.trans (Eq.symm ?_)
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne (by rw [hab]; exact hp) (by rw [hab]; exact hq) hpq

lemma four_pts {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter fun p => p ∈ L).card = 4 := by
  dsimp only [linesWithPointsFor] at hL
  have e : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter fun p => p ∈ L : Finset ℝ²) : Set ℝ²) := by
    ext p
    simp [and_comm]
  have h := hL.2
  rwa [e, Set.ncard_coe_finset] at h

/-- A line with two distinct points at the same height moves freely in the first coordinate. -/
lemma level_mem {L : AffineSubspace ℝ ℝ²} {a b s : ℝ²} (ha : a ∈ L) (hb : b ∈ L) (hs : s ∈ L)
    (hab : a ≠ b) (hk : a 1 = b 1) : s + EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ L := by
  have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hj : b 0 - a 0 ≠ 0 := by
    intro h
    apply hab
    ext i
    rcases two i with hi | hi <;> rw [hi]
    · linarith
    · exact hk
  have e : (b 0 - a 0)⁻¹ • (b -ᵥ a) +ᵥ s = s + EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    ext i
    simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, PiLp.single_apply]
    rcases two i with hi | hi <;> rw [hi]
    · rw [if_pos rfl, inv_mul_cancel₀ hj, add_comm]
    · rw [if_neg h10, hk]
      ring
  rw [← e]
  exact AffineSubspace.vadd_mem_of_mem_direction
    (L.direction.smul_mem _ (L.vsub_mem_direction hb ha)) hs

end OMA.ScoutLevelHalf

open OMA.ScoutLevelHalf in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R3.H1 := by
  intro δ hδ
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / δ)
  refine ⟨N, fun S hS A hAc hA => ?_⟩
  set bad : Finset (AffineSubspace ℝ ℝ²) :=
    A.filter (fun L => ∃ a ∈ S, ∃ b ∈ S, a ∈ L ∧ b ∈ L ∧ a ≠ b ∧ a 1 = b 1) with hbad
  have hcount : 4 * bad.card ≤ S.card := by
    have key : ∀ L ∈ bad, ∀ s ∈ L, L = line[ℝ, s, s + EuclideanSpace.single (0 : Fin 2) (1 : ℝ)] := by
      intro L hL s hs
      obtain ⟨hLA, a, _, b, _, haL, hbL, hab, hk⟩ := Finset.mem_filter.1 hL
      refine eq_line (hA L hLA) hs (level_mem haL hbL hs hab hk) ?_
      intro h
      have := congrArg (fun v : ℝ² => v 0) h
      simp at this
    have hdisj : (bad : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
        (fun L => S.filter fun p => p ∈ L) := by
      intro L hL M hM hne
      refine Finset.disjoint_left.2 fun s hsL hsM => hne ?_
      rw [key L hL s (Finset.mem_filter.1 hsL).2, key M hM s (Finset.mem_filter.1 hsM).2]
    have h4 : ∀ L ∈ bad, (S.filter fun p => p ∈ L).card = 4 :=
      fun L hL => four_pts (hA L (Finset.mem_filter.1 hL).1)
    have hsub : bad.biUnion (fun L => S.filter fun p => p ∈ L) ⊆ S :=
      Finset.biUnion_subset.2 fun L _ => Finset.filter_subset _ _
    have h := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul] at h
    omega
  refine ⟨A \ bad, Finset.sdiff_subset, ?_, ?_⟩
  · have hsplit : (A \ bad).card + bad.card = A.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hsplit' : ((A \ bad).card : ℝ) + (bad.card : ℝ) = (A.card : ℝ) := by
      exact_mod_cast hsplit
    have h4 : 4 * (bad.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcount
    have hSN : (N : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS
    have h1 : 1 ≤ δ * (S.card : ℝ) := by
      have h := (hN.trans hSN)
      rw [div_le_iff₀ hδ] at h
      linarith
    have h2 : (S.card : ℝ) ≤ δ * (S.card : ℝ) ^ 2 := by
      have h := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) S.card)
      nlinarith
    have h3 : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    linarith
  · intro L hL p hp q hq hpL hqL hpq h
    obtain ⟨hLA, hn⟩ := Finset.mem_sdiff.1 hL
    exact hn (Finset.mem_filter.2 ⟨hLA, p, hp, q, hq, hpL, hqL, hpq, h⟩)
