import OMAStatements.S_mo_153154
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_153154.main := by
  intro n C hn _ h
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ n^2/2) h 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hs
  apply le_of_mul_le_mul_right (a := n^3) _ (by positivity)
  nlinarith only [hs]
