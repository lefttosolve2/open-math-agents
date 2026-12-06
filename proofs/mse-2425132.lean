import OMAStatements.S_mse_2425132
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2425132.main := by
  have h0 : Filter.Tendsto (fun n : ℕ => 1 / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).sub ((h0.pow 2).const_mul 5)
  have h3 := (tendsto_const_nhds (x := (1 : ℝ))).div h2 (by norm_num)
  have h1 : Filter.Tendsto (fun n : ℕ => 1 / (1 - 1 / (n : ℝ) - 5 * (1 / (n : ℝ)) ^ 2)) Filter.atTop (nhds 1) :=
    h3.mono_right (le_of_eq (congrArg nhds (by norm_num)))
  apply h1.congr'
  filter_upwards [Filter.eventually_ge_atTop 4] with n hn
  have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have e : (1 : ℝ) - 1 / n - 5 * (1 / n) ^ 2 = ((n : ℝ) ^ 2 - n - 5) / (n : ℝ) ^ 2 := by
    field_simp <;> ring
  rw [e, one_div_div]
