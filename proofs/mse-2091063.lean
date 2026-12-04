import OMAStatements.S_mse_2091063
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2091063.main := by
  intro x y z hx hy hz hs
  have key : ∀ t : ℝ, 0 < t → t - 1 ≤ t * Real.log t := by
    intro t ht
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
    rw [Real.log_inv] at h1
    have h2 : t * (t⁻¹ - 1) = 1 - t := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 ht.le]
  have e : x ^ x * y ^ y * z ^ z = Real.exp (Real.log x * x + Real.log y * y + Real.log z * z) := by
    rw [Real.exp_add, Real.exp_add, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy, Real.rpow_def_of_pos hz]
  rw [e]
  apply Real.one_le_exp
  nlinarith [key x hx, key y hy, key z hz]
