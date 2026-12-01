import OMAStatements.S_mse_4655227
-- Credit: @Oceanswave

theorem OMA.solution : type_of% @OMA.S_mse_4655227.main := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : Real.pi / 3 < Real.arccos (1 / 3) := by
    have hlt := Real.arccos_lt_arccos (by norm_num : (-1 : ℝ) ≤ 1 / 3)
      (by norm_num : (1 / 3 : ℝ) < 1 / 2) (by norm_num)
    rwa [← Real.cos_pi_div_three, Real.arccos_cos (by linarith) (by linarith)] at hlt
  have h2 : Real.arccos (1 / 3) < 2 * Real.pi / 5 := by
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hsqrt0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    have hcos : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
      rw [mul_div_assoc, Real.cos_two_mul, Real.cos_pi_div_five]
      linear_combination hsq / 8
    have hlt := Real.arccos_lt_arccos (x := Real.cos (2 * Real.pi / 5)) (y := 1 / 3)
      (by rw [hcos]; linarith) (by rw [hcos]; nlinarith) (by norm_num)
    rwa [Real.arccos_cos (by linarith) (by linarith)] at hlt
  refine ⟨h1, h2, fun n hn => ?_⟩
  rcases le_or_gt n 5 with hle | hgt
  · have hnr : (n : ℝ) ≤ 5 := by exact_mod_cast hle
    nlinarith [Real.arccos_nonneg (1 / 3)]
  · have hnr : (6 : ℝ) ≤ n := by exact_mod_cast hgt
    nlinarith
