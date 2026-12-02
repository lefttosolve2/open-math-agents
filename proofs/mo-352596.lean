import OMAStatements.S_mo_352596

theorem OMA.solution : type_of% @OMA.S_mo_352596.main := by
  intro a b
  constructor
  · intro h
    have h1 := h (Real.pi / 2)
    have h2 : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [h2, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_pi, Real.cos_pi] at h1
    have hab : a * b = 0 := by linarith
    exact mul_eq_zero.mp hab
  · rintro (rfl | rfl) x <;> ring
