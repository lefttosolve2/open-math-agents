import OMAStatements.S_mo_309764
import Mathlib

open Set

theorem OMA.solution : type_of% @OMA.S_mo_309764.main := by
  dsimp
  constructor
  · norm_num
  constructor
  · norm_num
  constructor
  · intro x hx
    have hx1 : x ≤ 1 := hx.2
    rw [abs_of_nonpos (sub_nonpos.mpr hx1)]
    ring
  · intro x y
    rw [Real.dist_eq, Real.dist_eq, show 1 - |x - 1| - (1 - |y - 1|) = -(|x - 1| - |y - 1|) by ring, abs_neg]
    simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (x - 1) (y - 1)
