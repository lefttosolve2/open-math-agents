import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H1_R1

-- Step EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.variants.two_le.R1.H1.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.variants.two_le.R1.H1.R1.H1.R1.H1.R1
-- Credit: @markgoho
-- H2 := ∀ (P : ℤ → Prop) [DecidablePred P] (H : ℕ),   ((Finset.Icc 1 H).filter fun a : ℕ ↦ Squarefree a ∧ a % 4 = 1 ∧ P (a : ℤ)).card ≤     {d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d ∧ P d}.ncard

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro P _ H
  have hfin : {d ∈ EllipticCurveRank.RatEllipticCurve.twistIndexLE H | Squarefree d ∧ P d}.Finite :=
    (Set.finite_Icc (-(H : ℤ)) H).subset (fun d h => abs_le.mp h.1.2)
  rw [← Finset.card_image_of_injOn (f := fun a : ℕ => (a : ℤ))
    (Nat.cast_injective.injOn), ← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard _ hfin
  intro d hd
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
    Finset.mem_Icc] at hd
  obtain ⟨a, ⟨⟨ha1, haH⟩, hsq, _, hP⟩, rfl⟩ := hd
  refine ⟨⟨?_, ?_⟩, Int.squarefree_natCast.mpr hsq, hP⟩
  · exact_mod_cast (by omega : a ≠ 0)
  · rw [abs_of_nonneg (by positivity)]
    exact_mod_cast haH
