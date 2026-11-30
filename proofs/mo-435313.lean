import OMAStatements.S_mo_435313

private theorem sqrt_cube (a : ℝ) (ha : 0 ≤ a) :
    (√a) ^ 3 = Real.rpow a (3 / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ha]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_435313.main := by
  intro x y
  have hx := sqrt_cube |x| (abs_nonneg x)
  have hy := sqrt_cube |y| (abs_nonneg y)
  constructor
  · intro h
    exact ⟨√|x|, √|y|, Real.sqrt_nonneg _, Real.sqrt_nonneg _,
      Real.sq_sqrt (abs_nonneg x), Real.sq_sqrt (abs_nonneg y), by simpa only [hx, hy] using h⟩
  · rintro ⟨u, v, hu, hv, hux, hvy, h⟩
    rw [← hx, ← hy, ← hux, ← hvy, Real.sqrt_sq hu, Real.sqrt_sq hv]
    exact h
