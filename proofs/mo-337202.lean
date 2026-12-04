import OMAStatements.S_mo_337202
import Mathlib

open OMA.S_mo_337202


theorem OMA.solution : type_of% @OMA.S_mo_337202.main := by
  intro a b c d h1 h2 h3
  have e1 : c*d = a*b := by linarith
  have e2 : (c*d)^2 = (a*b)^2 := by rw [e1]
  have e3 : c^2 = 1 + a^2 := by linarith
  have e4 : d^2 = 1 + b^2 := by linarith
  have e5 : (1 + a^2) * (1 + b^2) = a^2 * b^2 := by rw [← e3, ← e4]; linear_combination e2
  nlinarith [sq_nonneg a, sq_nonneg b]
