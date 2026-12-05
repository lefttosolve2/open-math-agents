import OMAStatements.S_mo_413968

theorem OMA.solution : type_of% @OMA.S_mo_413968.main := by
  intro c φ h
  dsimp
  refine ⟨h.const_mul _, ?_⟩
  intro z
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    mul_pow, ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
  have he : c + (↑(2 : ℕ) : ℝ) * (-c / 2) = 0 := by norm_num <;> ring
  rw [he, Real.exp_zero, one_mul]
