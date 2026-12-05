import OMAStatements.S_mo_413968

open OMA.S_mo_413968

theorem OMA.solution : type_of% @OMA.S_mo_413968.main := by
  intro c φ hφ
  refine ⟨(differentiable_const _).mul hφ, fun z => ?_⟩
  have h : Real.exp c * Real.exp (-c / 2) ^ 2 = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    ring_nf
    simp
  have hn : ‖((Real.exp (-c / 2) : ℝ) : ℂ) * φ z‖ = Real.exp (-c / 2) * ‖φ z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  show Real.exp c * ‖((Real.exp (-c / 2) : ℝ) : ℂ) * φ z‖ ^ 2 = ‖φ z‖ ^ 2
  rw [hn, mul_pow, ← mul_assoc, h, one_mul]
