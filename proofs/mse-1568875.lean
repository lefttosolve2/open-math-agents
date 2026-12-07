import OMAStatements.S_mse_1568875
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1568875.main := by
  have h : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (1 + 1 / (n : ℝ) + (1 / (n : ℝ)) ^ 2)) Filter.atTop (nhds (1 / (1 + 0 + 0 ^ 2))) :=
    tendsto_const_nhds.div ((tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat).add
      (tendsto_one_div_atTop_nhds_zero_nat.pow 2)) (by norm_num)
  rw [show (1 : ℝ) / (1 + 0 + 0 ^ 2) = 1 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
