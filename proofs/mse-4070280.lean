import OMAStatements.S_mse_4070280
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4070280.main := by
  intro a b ha hab
  have hb : 0 < b := ha.trans hab
  have hr : Filter.Tendsto (fun n : ℕ => (a / b) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hb).mpr hab)
  have h := ((hr.const_mul a).add (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => b) Filter.atTop (nhds b))).div
    (hr.add (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1))) (by norm_num)
  rw [show (a * 0 + b) / (0 + 1) = b by norm_num] at h
  refine h.congr (fun n => ?_)
  have hbn : (0 : ℝ) < b ^ n := pow_pos hb n
  have han : (0 : ℝ) < a ^ n := pow_pos ha n
  show (a * (a / b) ^ n + b) / ((a / b) ^ n + 1) = (a ^ (n + 1) + b ^ (n + 1)) / (a ^ n + b ^ n)
  rw [div_pow, div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  ring
