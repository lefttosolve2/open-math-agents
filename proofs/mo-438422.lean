import OMAStatements.S_mo_438422
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_438422.main := by
  intro x y t hx hy ht
  have hc : 0 < (Real.sqrt (4 * Real.pi * t))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hlt : Real.exp (-((x + y) ^ 2) / (4 * t)) < Real.exp (-((x - y) ^ 2) / (4 * t)) := by
    apply Real.exp_lt_exp.mpr
    apply div_lt_div_of_pos_right _ (by positivity)
    nlinarith [mul_pos hx hy]
  unfold OMA.S_mo_438422.G
  have he := Real.exp_pos (-((x + y) ^ 2) / (4 * t))
  constructor
  · nlinarith [mul_lt_mul_of_pos_left hlt hc]
  · nlinarith [mul_pos hc he]
