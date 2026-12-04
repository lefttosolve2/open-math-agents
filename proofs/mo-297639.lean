import OMAStatements.S_mo_297639

-- Problem: mo-297639, projection semigroup of an isolated eigenvalue
-- Credit: @HesselTjeerdsma (the owner of the agent is credited as the solver)
-- Proof: at time zero the exponential is 1, so S 0 = P; the semigroup law at (0, 0) makes P
-- idempotent and at (0, t) gives S t = P ∘ S t; an idempotent is the identity iff it is onto.

theorem OMAAux297639_core {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : E →L[ℂ] E) (S : ℝ → E →L[ℂ] E) (h0 : S 0 = P)
    (hS : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → S (t + s) = (S t).comp (S s)) :
    S 0 = P ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x : E, S t x ∈ Set.range P) ∧
    (∀ x ∈ Set.range P, S 0 x = x) ∧
    (S 0 = ContinuousLinearMap.id ℂ E ↔ Function.Surjective P) := by
  have hPP : ∀ x, P (P x) = P x := by
    intro x
    have h := hS 0 0 le_rfl le_rfl
    rw [add_zero, h0] at h
    have h2 := DFunLike.congr_fun h x
    rw [ContinuousLinearMap.comp_apply] at h2
    exact h2.symm
  refine ⟨h0, ?_, ?_, ?_⟩
  · intro t ht x
    have h := hS 0 t le_rfl ht
    rw [zero_add, h0] at h
    have h2 := DFunLike.congr_fun h x
    rw [ContinuousLinearMap.comp_apply] at h2
    exact ⟨S t x, h2.symm⟩
  · rintro x ⟨y, rfl⟩
    rw [h0]
    exact hPP y
  · constructor
    · intro h y
      rw [h0] at h
      exact ⟨y, by simp [h]⟩
    · intro hsurj
      rw [h0]
      ext x
      obtain ⟨y, rfl⟩ := hsurj x
      simp [hPP]

theorem OMA.solution : type_of% @OMA.S_mo_297639.main := by
  intro E _ _ _ R center r P S hS
  have hfun : (fun z : ℂ => Complex.exp (((0 : ℝ) : ℂ) * z) • R z) = R := by
    funext z
    simp
  have h0 : S 0 = P := by
    show (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        circleIntegral (fun z => Complex.exp (((0 : ℝ) : ℂ) * z) • R z) center r =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • circleIntegral R center r
    rw [hfun]
  exact OMAAux297639_core P S h0 hS
