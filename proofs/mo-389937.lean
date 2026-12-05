import OMAStatements.S_mo_389937

theorem OMA.solution : type_of% @OMA.S_mo_389937.main := by
  intro H _ _ u p μ _ γ hγ hae hmass hint t ht
  have h1 : ‖u t - p‖ ^ 2 ≤ (Real.exp (-γ * t) * ‖u 0 - p‖) ^ 2 := by
    rw [hint t ht, mul_pow, ← hmass]
    have hb : (∫ x : ℝ, Real.exp (-2 * t * x) ∂μ) ≤ ∫ _x : ℝ, Real.exp (-2 * t * γ) ∂μ := by
      apply MeasureTheory.integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le)
      · exact MeasureTheory.integrable_const _
      · filter_upwards [hae] with x hx
        apply Real.exp_le_exp.mpr
        nlinarith
    rw [MeasureTheory.integral_const, smul_eq_mul] at hb
    have he : Real.exp (-2 * t * γ) = Real.exp (-γ * t) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [he] at hb
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h1
