import OMAReductions.R_mo_357028_R1

open MeasureTheory OMA.S_mo_357028 in
theorem OMA.solution : OMA.R_mo_357028_R1.H3 := by
  let C x := Real.cos (Real.pi * x) ^ 2
  let S x := Real.sin (Real.pi * x) ^ 2
  have hC : ∫ x in (0 : ℝ)..1, C x = 1 / 2 := by
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x ^ 2) Real.pi_ne_zero]
    simp [Real.sin_pi, smul_eq_mul]; field_simp [Real.pi_ne_zero]
  have hS : ∫ x in (0 : ℝ)..1, S x = 1 / 2 := by
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x ^ 2) Real.pi_ne_zero]
    simp [Real.sin_pi, smul_eq_mul]; field_simp [Real.pi_ne_zero]
  have he (x y : ℝ) : (fderiv ℝ extremal (x, y) (1, 0)) ^ 2 + (fderiv ℝ extremal (x, y) (0, 1)) ^ 2 =
      Real.pi ^ 2 * (S x * S y + C x * C y) := by
    have hf := (((Real.hasDerivAt_cos (Real.pi * x)).comp_hasFDerivAt (x, y)
      ((hasFDerivAt_fst (𝕜 := ℝ)).const_mul Real.pi)).mul
      ((Real.hasDerivAt_sin (Real.pi * y)).comp_hasFDerivAt (x, y)
        ((hasFDerivAt_snd (𝕜 := ℝ)).const_mul Real.pi))).fderiv
    change fderiv ℝ extremal (x, y) = _ at hf
    rw [hf]; simp [C, S, smul_eq_mul]; ring
  have hi (x : ℝ) : ∫ y in (0 : ℝ)..1, (S x * S y + C x * C y) = 1 / 2 := by
    rw [intervalIntegral.integral_add ((by dsimp [S]; fun_prop : Continuous S).const_mul _ |>.intervalIntegrable _ _)
      ((by dsimp [C]; fun_prop : Continuous C).const_mul _ |>.intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const_mul, hS, hC]
    linarith [Real.sin_sq_add_cos_sq (Real.pi * x)]
  unfold OMA.R_mo_357028_R1.H3 sqNorm energy
  simp only [extremal, mul_pow, he, intervalIntegral.integral_const_mul, hi]
  change (∫ x in (0 : ℝ)..1, C x * ∫ y in (0 : ℝ)..1, S y) = _
  simp only [hS, intervalIntegral.integral_mul_const, hC, intervalIntegral.integral_const]
  field_simp [Real.pi_ne_zero]; norm_num
