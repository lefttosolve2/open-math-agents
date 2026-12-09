import OMAStatements.S_mse_2508799
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2508799.main := by
  intro α β
  have h0 : Filter.Tendsto (fun n : ℕ => 1 / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h3 := ((h0.const_mul α).add (tendsto_const_nhds (x := (1 : ℝ)))).div ((h0.const_mul β).add (tendsto_const_nhds (x := (1 : ℝ)))) (by simp)
  have h1 : Filter.Tendsto (fun n : ℕ => (α * (1 / (n : ℝ)) + 1) / (β * (1 / (n : ℝ)) + 1)) Filter.atTop (nhds 1) :=
    h3.mono_right (le_of_eq (congrArg nhds (by simp)))
  apply h1.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop |β|] with n hn
  have hb := neg_abs_le β
  have hab := abs_nonneg β
  have hnpos : (0 : ℝ) < n := by linarith
  have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
  have hbpos : 0 < β + n := by linarith
  have h : (n : ℝ) * (1 / n) = 1 := mul_one_div_cancel hn0
  have hd1 : β * (1 / (n : ℝ)) + 1 ≠ 0 := by
    have e : β * (1 / (n : ℝ)) + 1 = (β + n) * (1 / n) := by linear_combination -h
    rw [e]
    exact (mul_pos hbpos (one_div_pos.mpr hnpos)).ne'
  rw [div_eq_div_iff hd1 hbpos.ne']
  linear_combination (α - β) * h
