import OMAStatements.S_mo_212259
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_212259.main := by
  constructor
  · intro x y hxy
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    field_simp [hne]
    ring
  · have hfn : (fun t : ℝ => t + (1 - t)) = fun _ => (1 : ℝ) := by
      funext t; ring
    rw [hfn, intervalIntegral.integral_const]
    norm_num
