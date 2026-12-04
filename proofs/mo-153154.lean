import OMAStatements.S_mo_153154
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_153154.main := by
  intro n C hn hC h
  have hs : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn.le
  have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have h3 : Real.sqrt (n ^ 3) = n * Real.sqrt n := by
    rw [show n ^ 3 = n ^ 2 * n by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hn.le]
  rw [h3] at h
  have h4 : Real.sqrt n ≤ 2 * C := by
    by_contra hc
    push_neg at hc
    have : n ^ 2 / 2 > C * (n * Real.sqrt n) := by nlinarith [mul_pos hn hs0]
    linarith
  nlinarith
