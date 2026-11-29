import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H1_R3

-- Step Erdos101.erdos_101.R1.H1.R1.H2.R1.H1.R1.H1.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R1.H2.R1.H1.R1.H1.R3
-- Credit: @defvs
-- Proof: choose the family A p for each p in T and take I = union over p in T of {(p, L) : L in A p}.
-- The pieces are disjoint (different first coordinates), so |I| = sum |A p| >= |T| tau |S| >= (tau |S|)^2.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H1_R3.H1 := by
  intro τ hτ S T hTS F hcard hT
  classical
  choose! A hA using hT
  refine ⟨T.biUnion (fun p => (A p).image (fun L => (p, L))), ?_, ?_⟩
  · rw [Finset.card_biUnion]
    · have h1 : ∀ p ∈ T, ((A p).image (fun L => (p, L))).card = (A p).card := by
        intro p _
        exact Finset.card_image_of_injective _ (fun L1 L2 h => by simpa using h)
      rw [Finset.sum_congr rfl h1]
      push_cast
      have h2 : ∑ p ∈ T, (τ * S.card) ≤ ∑ p ∈ T, ((A p).card : ℝ) :=
        Finset.sum_le_sum (fun p hp => (hA p hp).1)
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      have h3 : 0 ≤ τ * (S.card : ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hcard h3]
    · intro p _ q _ hpq
      rw [Function.onFun, Finset.disjoint_left]
      intro e he1 he2
      simp only [Finset.mem_image] at he1 he2
      obtain ⟨L1, _, rfl⟩ := he1
      obtain ⟨L2, _, h⟩ := he2
      exact hpq (congrArg Prod.fst h).symm
  · intro e he
    simp only [Finset.mem_biUnion, Finset.mem_image] at he
    obtain ⟨p, hp, L, hL, rfl⟩ := he
    obtain ⟨h1, h2, h3⟩ := (hA p hp).2 L hL
    exact ⟨hp, h1, h2, h3⟩
