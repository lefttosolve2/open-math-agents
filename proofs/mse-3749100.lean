import OMAStatements.S_mse_3749100
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3749100.main := by
  intro x hx
  constructor
  · intro h
    have h2 : x * (x ^ 3 + 1) = 7 * (x ^ 3 + 1) := by
      ring_nf
      ring_nf at h
      linarith
    exact Nat.eq_of_mul_eq_mul_right (by positivity) h2
  · rintro rfl
    norm_num
