import OMAStatements.S_mse_5091826

open OMA.S_mse_5091826 Set intervalIntegral

private theorem evaluate (x : ℝ) (hx : 0 ≤ x) : imageOfOne x = 2*Real.sqrt x := by
  unfold imageOfOne
  rw [intervalIntegral.integral_comp_sub_left (fun y : ℝ => (Real.sqrt y)⁻¹) x, sub_self, sub_zero]
  calc
    (∫ y in (0:ℝ)..x, (Real.sqrt y)⁻¹) = ∫ y in (0:ℝ)..x, y ^ (-(1/2) : ℝ) := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le hx] at hy
      change (Real.sqrt y)⁻¹ = y ^ (-(1/2) : ℝ)
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hy.1]
    _ = 2*Real.sqrt x := by
      rw [integral_rpow (Or.inl (by norm_num)), show -(1/2:ℝ)+1 = 1/2 by norm_num,
        Real.zero_rpow (by norm_num), sub_zero, Real.sqrt_eq_rpow]
      ring

theorem OMA.solution : type_of% @OMA.S_mse_5091826.main := by
  refine ⟨evaluate, ?_⟩
  calc
    (∫ x in (0:ℝ)..1, (imageOfOne x)^2) = ∫ x in (0:ℝ)..1, 4*x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
      change (imageOfOne x)^2 = 4*x
      rw [evaluate x hx.1]
      nlinarith [Real.sq_sqrt hx.1]
    _ = 2 := by rw [intervalIntegral.integral_const_mul, integral_id]; norm_num