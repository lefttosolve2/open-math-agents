import OMAStatements.S_mo_352596
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_352596.main := by
  intro a b
  constructor
  · intro H
    have h := H (Real.pi / 2)
    have e : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [e, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_pi, Real.cos_pi] at h
    have hab : a * b = 0 := by linarith
    exact mul_eq_zero.mp hab
  · rintro (rfl | rfl) x <;> ring
