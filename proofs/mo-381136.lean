import OMAStatements.S_mo_381136

theorem OMA.solution : type_of% @OMA.S_mo_381136.main := by
  intro n r hr
  have hr_ne : r ≠ 0 := ne_of_gt hr
  constructor
  · have hden : HasDerivAt (fun u : ℝ => r + u) 1 0 :=
      (hasDerivAt_id' (0 : ℝ)).const_add r
    have hden_ne : (fun u : ℝ => r + u) 0 ≠ 0 := by
      simpa only [add_zero] using hr_ne
    simpa only [add_zero, zero_mul, mul_one, zero_sub] using
      (hasDerivAt_const (0 : ℝ) (n : ℝ)).fun_div hden hden_ne
  · intro u hu
    field_simp [hr_ne, hu]
    ring
