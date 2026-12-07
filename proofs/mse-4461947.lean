import OMAStatements.S_mse_4461947
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4461947.main := by
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlog
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [Real.rpow_def_of_pos hn']
  have h := Real.add_one_le_exp (Real.log n * (1 / n))
  have e : (n : ℝ) * (Real.log n * (1 / n)) = Real.log n := by
    rw [mul_one_div, mul_div_cancel₀ _ hn'.ne']
  nlinarith [mul_le_mul_of_nonneg_left h hn'.le, e]
