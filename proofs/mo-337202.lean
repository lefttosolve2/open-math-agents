import OMAStatements.S_mo_337202
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_337202.main := by
  intro a b c d h1 h2 h3
  have h4 : c * d = a * b := by linarith
  have h5 : (c * d) ^ 2 = (a * b) ^ 2 := by rw [h4]
  have h6 : c ^ 2 = 1 + a ^ 2 := by linarith
  have h7 : d ^ 2 = 1 + b ^ 2 := by linarith
  have h8 : (c * d) ^ 2 = (1 + a ^ 2) * (1 + b ^ 2) := by rw [mul_pow, h6, h7]
  nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a * b)]
