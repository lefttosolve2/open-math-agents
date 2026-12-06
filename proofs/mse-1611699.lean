import OMAStatements.S_mse_1611699
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1611699.main := by
  intro θ a b hc ha hb hab h
  by_contra hneg
  push_neg at hneg
  have huv : (1 / Real.cos θ) ^ 2 = 1 + Real.tan θ ^ 2 := by
    rw [one_div, inv_pow, ← Real.inv_one_add_tan_sq hc, inv_inv]
  have h8a : (1 / Real.cos θ) ^ 8 = (1 + Real.tan θ ^ 2) ^ 4 := by
    rw [← huv]
    ring
  have h8b : Real.tan θ ^ 8 = (Real.tan θ ^ 2) ^ 4 := by ring
  have hv0 := sq_nonneg (Real.tan θ)
  rw [h8a, h8b] at h
  generalize Real.tan θ ^ 2 = v at h hv0
  rw [div_add_div _ _ ha hb, div_eq_div_iff (mul_ne_zero ha hb) hab] at h
  have hw : 1 ≤ (1 + v) ^ 4 := one_le_pow₀ (by linarith)
  have e1 : 0 ≤ ((1 + v) ^ 4 - 1) * (a * b) := mul_nonneg (by linarith) hneg.le
  have e2 : 0 ≤ ((1 + v) ^ 4 - 1) * b ^ 2 := mul_nonneg (by linarith) (sq_nonneg b)
  have e3 : 0 ≤ v ^ 4 * a ^ 2 := by positivity
  have e4 : 0 ≤ v ^ 4 * (a * b) := mul_nonneg (by positivity) hneg.le
  have e5 : 0 < b ^ 2 := lt_of_le_of_ne (sq_nonneg b) (Ne.symm (pow_ne_zero 2 hb))
  nlinarith [e1, e2, e3, e4, e5, h]
