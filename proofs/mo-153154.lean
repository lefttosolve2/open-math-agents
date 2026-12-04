import OMAStatements.S_mo_153154
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_153154.main := by
  intro n C hn hC h
  set s := Real.sqrt n with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hn
  have hss : s ^ 2 = n := Real.sq_sqrt hn.le
  have h3 : Real.sqrt (n ^ 3) = s ^ 3 := by
    rw [← hss, show (s ^ 2) ^ 3 = (s ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [h3, ← hss] at h
  rw [← hss]
  have h4 : s ^ 3 * (s / 2 - C) ≤ 0 := by nlinarith
  have h5 : s / 2 - C ≤ 0 := by
    by_contra hc
    push_neg at hc
    have : 0 < s ^ 3 * (s / 2 - C) := mul_pos (by positivity) hc
    linarith
  nlinarith
