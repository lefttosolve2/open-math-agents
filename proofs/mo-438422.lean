import OMAStatements.S_mo_438422
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_438422.main := by
  intro x y t hx hy ht
  have hc : 0 < (Real.sqrt (4 * Real.pi * t))⁻¹ := by
    apply inv_pos.mpr
    apply Real.sqrt_pos.mpr
    exact mul_pos (mul_pos (by norm_num) Real.pi_pos) ht
  have he : Real.exp (-((x + y) ^ 2) / (4 * t)) ≤ Real.exp (-((x - y) ^ 2) / (4 * t)) := by
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_pos hx hy]
  have h1 := mul_le_mul_of_nonneg_left he hc.le
  have h2 : 0 < (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-((x + y) ^ 2) / (4 * t)) :=
    mul_pos hc (Real.exp_pos _)
  unfold OMA.S_mo_438422.G
  constructor
  · linarith
  · linarith
