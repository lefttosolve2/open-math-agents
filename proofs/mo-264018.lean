import OMAStatements.S_mo_264018
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_264018.main := by
  intro a b c d ha hb hc hd
  apply Real.le_sqrt_of_sq_le
  have h1 := Real.sq_sqrt (mul_nonneg ha hb)
  have h2 := Real.sq_sqrt (mul_nonneg hc hd)
  have h3 : Real.sqrt (a*b) * Real.sqrt (c*d) = Real.sqrt ((a*d)*(b*c)) := by
    rw [← Real.sqrt_mul (mul_nonneg ha hb)]; ring_nf
  have h4 := Real.sqrt_le_sqrt (show (a*d)*(b*c) ≤ ((a*d+b*c)/2)^2 by nlinarith [sq_nonneg (a*d-b*c)])
  rw [Real.sqrt_sq (by positivity)] at h4
  nlinarith
