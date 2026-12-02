import OMAStatements.S_mo_247468
import Mathlib

open OMA.S_mo_247468

theorem OMA.solution : type_of% @OMA.S_mo_247468.main := by
  intro s μ hs hm hm1
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hx : 0 ≤ (1-μ)/s := div_nonneg (by linarith) (le_of_lt hs)
  have hxs : ((1-μ)/s)*s = 1-μ := by field_simp
  constructor
  · rw [hxs, abs_of_nonpos (by linarith)]
    linarith
  · intro w hw
    have hwlow := (abs_le.mp hw).1
    have hwx : (1-μ)/s ≤ w := by nlinarith
    rw [abs_of_nonneg hx]
    exact hwx.trans (le_abs_self w)