import OMAReductions.R_mo_83550_R1

theorem OMA.solution : OMA.R_mo_83550_R1.H1 := by
  intro h
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := h (b * Real.pi / 2)
  refine ⟨N, fun n hn => ?_⟩
  have hp := Real.pi_pos
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = round ((n : ℝ) / Real.pi) := ⟨_, rfl⟩
  have h1 : |(n : ℝ) - m * Real.pi| ≤ Real.pi / 2 := by
    have h2 := abs_sub_round ((n : ℝ) / Real.pi)
    rw [← hm] at h2
    have e : (n : ℝ) - m * Real.pi = ((n : ℝ) / Real.pi - m) * Real.pi := by
      rw [sub_mul, div_mul_cancel₀ _ hp.ne']
    rw [e, abs_mul, abs_of_pos hp]
    have := mul_le_mul_of_nonneg_right h2 hp.le
    linarith
  have h3 := Real.mul_abs_le_abs_sin h1
  have h4 : |Real.sin ((n : ℝ) - m * Real.pi)| = |Real.sin n| := by
    rw [Real.sin_sub_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]
  rw [h4] at h3
  have h5 := hN n hn m
  have h6 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (n : ℝ))
  have h7 : b = 2 / Real.pi * (b * Real.pi / 2) := by
    field_simp
  have h8 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 2 / Real.pi by positivity)
  have e : (n : ℝ) ^ 2 * (2 / Real.pi * |(n : ℝ) - m * Real.pi|)
      = 2 / Real.pi * ((n : ℝ) ^ 2 * |(n : ℝ) - m * Real.pi|) := by ring
  linarith
