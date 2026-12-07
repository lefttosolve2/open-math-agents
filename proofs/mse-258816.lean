import OMAStatements.S_mse_258816
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_258816.main := by
  intro x hx hxe
  rw [Real.rpow_def_of_pos hx, Real.exp_lt_exp]
  have he := Real.exp_pos 1
  have hx' := hx.ne'
  have he' := he.ne'
  have hex : 0 < Real.exp 1 * x := mul_pos he hx
  have hex1 : Real.exp 1 * x < 1 := by
    rw [lt_div_iff₀ he] at hxe
    linarith
  have hy : 0 < 1 / (Real.exp 1 * x) := by positivity
  have hy1 : 1 / (Real.exp 1 * x) ≠ 1 := by
    intro h
    rw [div_eq_one_iff_eq hex.ne'] at h
    linarith
  have hl := Real.log_lt_sub_one_of_pos hy hy1
  have hlog : Real.log (1 / (Real.exp 1 * x)) = -(1 + Real.log x) := by
    rw [one_div, Real.log_inv, Real.log_mul he' hx', Real.log_exp]
  rw [hlog] at hl
  have h3 : -Real.log x * x < 1 / Real.exp 1 := by
    have h4 : -Real.log x < 1 / (Real.exp 1 * x) := by linarith
    calc -Real.log x * x < 1 / (Real.exp 1 * x) * x := mul_lt_mul_of_pos_right h4 hx
      _ = 1 / Real.exp 1 := by first | (field_simp; done) | (field_simp; ring)
  have h5 : -1 / Real.exp 1 = -(1 / Real.exp 1) := by ring
  rw [h5]
  linarith
