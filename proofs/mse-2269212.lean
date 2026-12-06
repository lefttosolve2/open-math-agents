import OMAStatements.S_mse_2269212
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2269212.main := by
  intro x
  constructor
  · intro h
    by_contra hx
    have h2 : 2 * x ≠ 0 := mul_ne_zero two_ne_zero hx
    have h3 := Real.abs_sin_lt_abs h2
    rw [show Real.sin (2 * x) = -(2 * x) by linarith, abs_neg] at h3
    exact lt_irrefl _ h3
  · rintro rfl
    simp
