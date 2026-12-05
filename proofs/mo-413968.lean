import OMAStatements.S_mo_413968

theorem OMA.solution : type_of% @OMA.S_mo_413968.main := by
  intro c φ hφ
  dsimp only
  constructor
  · fun_prop
  · intro z
    have he : Real.exp c * Real.exp (-c / 2) * Real.exp (-c / 2) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      convert Real.exp_zero using 1 <;> ring
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      _ = (Real.exp c * Real.exp (-c / 2) * Real.exp (-c / 2)) * ‖φ z‖ ^ 2 := by ring
      _ = _ := by rw [he]; ring