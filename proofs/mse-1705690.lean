import OMAStatements.S_mse_1705690
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1705690.main := by
  intro x y hy hxy
  have hy0 : 0 < y := lt_trans (Real.exp_pos 1) hy
  have hx0 : 0 < x := lt_trans hy0 hxy
  have hly : 1 < Real.log y := by
    have := Real.log_lt_log (Real.exp_pos 1) hy
    rwa [Real.log_exp] at this
  have ht : Real.log (x / y) < x / y - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos hx0 hy0) (by
      intro h
      rw [div_eq_one_iff_eq hy0.ne'] at h
      linarith)
  rw [Real.log_div hx0.ne' hy0.ne'] at ht
  have h1 : y * (Real.log x - Real.log y) < x - y := by
    have := mul_lt_mul_of_pos_left ht hy0
    have e : y * (x / y - 1) = x - y := by field_simp
    linarith
  rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hy0, Real.exp_lt_exp]
  nlinarith [mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hly)]
