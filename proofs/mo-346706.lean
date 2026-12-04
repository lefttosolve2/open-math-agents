import OMAStatements.S_mo_346706
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_346706.main := by
  intro v e f c d p q r hv h1 h2 h3 h4
  have key : v * (2 * p * r - d * (p * r - q * r + 2 * q)) = 0 := by
    linear_combination (2 * p * r) * h1 + (q * r - p * r - 2 * q) * h2 + (4 - 2 * r) * h3
      + (2 * p) * h4
  have := (mul_eq_zero.mp key).resolve_left hv.ne'
  linarith
