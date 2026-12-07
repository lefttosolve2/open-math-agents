import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1

-- Step ERH.extended_riemann_hypothesis.R2.H2.R2.H1.R1.H1: hypothesis H1 of reduction ERH.extended_riemann_hypothesis.R2.H2.R2.H1.R1
-- Credit: @yidakra

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1.H1 := by
  refine ⟨fun q _ χ hχ s h0 h1 hz => ?_, fun χ hχ => ?_, fun χ => DirichletCharacter.LFunction_modOne_eq⟩
  · have g : ∀ {q : ℕ} (ψ : DirichletCharacter ℂ q) {s : ℂ}, 0 < s.re → ψ.gammaFactor s ≠ 0 := by
      intro q ψ s hs
      rcases ψ.even_or_odd with h | h
      · rw [h.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos hs
      · rw [h.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have hi : χ⁻¹.IsPrimitive := by
      rwa [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    have hs : s ≠ 0 := by rintro rfl; simp at h0
    have h1s : 1 - s ≠ 0 := sub_ne_zero.2 fun h => by rw [← h] at h1; norm_num at h1
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs), div_eq_zero_iff,
      or_iff_left (g χ h0)] at hz
    have hfe := hi.completedLFunction_one_sub s
    rw [inv_inv, hz, mul_zero] at hfe
    exact ⟨hi, by rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor _ _ (Or.inl h1s), hfe,
      zero_div]⟩
  · have : Subsingleton (ZMod 2)ˣ := ⟨by decide⟩
    rw [DirichletCharacter.isPrimitive_def, show χ = 1 from MulChar.ext fun a => by
      rw [Subsingleton.elim a 1, Units.val_one, map_one, map_one], DirichletCharacter.conductor_one] at hχ
    omega
