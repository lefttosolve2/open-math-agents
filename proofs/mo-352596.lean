import OMAStatements.S_mo_352596

open OMA.S_mo_352596

theorem OMA.solution : type_of% @OMA.S_mo_352596.main := by
  intro a b
  constructor
  · intro h
    have hx := h (Real.pi / 2)
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi, Real.cos_pi,
      Real.sin_pi_div_two, Real.cos_pi_div_two] at hx
    have hab : a * b = 0 := by
      nlinarith [hx]
    exact mul_eq_zero.mp hab
  · rintro (rfl | rfl) <;> intro x <;> ring
