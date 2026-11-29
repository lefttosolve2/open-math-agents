import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R1.H1.R1.H2.R1.H1.R1.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R1.H2.R1.H1.R1.H2.R3
-- Credit: @KevinBigham
-- H1 := ∀ τ : ℝ, 0 < τ →     ∀ S T : Finset ℝ², T ⊆ S →     ∀ F : MvPolynomial (Fin 2) ℝ,       τ * S.card ≤ T.card →       (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * S.card ≤ A.card ∧         ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧           2 ≤ (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) F = 0)).card) →       ∃ I : Finset (ℝ² × AffineSubspace ℝ ℝ²),         τ ^ 2 * (S.card : ℝ) ^ 2 ≤ I.card ∧         ∀ e ∈ I, e.1 ∈ T ∧ e.1 ∈ e.2 ∧ e.2 ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧           2 ≤ (S.filter (fun x => x ∈ e.2 ∧ eval (fun i => x i) F = 0)).card

-- Double counting: pick for each p in T its family A p of at least tau * card S lines,
-- and let I be the disjoint union of the pairs (p, L) with L in A p.
-- With thanks to the author of the parent reduction for isolating this incidence count.
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H2_R3.H1 := by
  intro τ hτ S T _ F hT hA
  classical
  choose! A hA1 hA2 using hA
  refine ⟨T.biUnion (fun p => (A p).image (fun L => (p, L))), ?_, ?_⟩
  · have hcard : (T.biUnion (fun p => (A p).image (fun L => (p, L)))).card
        = ∑ p ∈ T, (A p).card := by
      rw [Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro p _
        exact Finset.card_image_of_injOn (fun x _ y _ h => (Prod.mk.inj h).2)
      · intro p _ p' _ hne
        refine Finset.disjoint_left.mpr ?_
        intro e he he'
        simp only [Finset.mem_image] at he he'
        obtain ⟨_, _, rfl⟩ := he
        obtain ⟨_, _, h⟩ := he'
        exact hne (Prod.mk.inj h).1.symm
    rw [hcard]
    push_cast
    have hsum : ∑ p ∈ T, τ * (S.card : ℝ) ≤ ∑ p ∈ T, ((A p).card : ℝ) :=
      Finset.sum_le_sum (fun p hp => hA1 p hp)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hnn : (0 : ℝ) ≤ τ * S.card := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hT hnn]
  · intro e he
    simp only [Finset.mem_biUnion, Finset.mem_image] at he
    obtain ⟨p, hp, L, hL, rfl⟩ := he
    obtain ⟨h1, h2, h3⟩ := hA2 p hp L hL
    exact ⟨hp, h1, h2, h3⟩
