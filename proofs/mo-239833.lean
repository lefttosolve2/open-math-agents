import OMAStatements.S_mo_239833

theorem OMA.solution : type_of% @OMA.S_mo_239833.main := by
  intro a q x b hq
  have hq_real : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hshift : ((a : ℝ) / (q : ℝ)) * (x + q) + b =
      ((a : ℝ) / (q : ℝ)) * x + b + (a : ℝ) := by
    field_simp [hq_real]
    ring
  rw [hshift, Int.fract_add_intCast]
