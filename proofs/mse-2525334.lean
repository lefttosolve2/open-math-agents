import OMAStatements.S_mse_2525334
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2525334.main := by
  have hS1 : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (k : ℝ) = (n : ℝ) * (n + 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast
      ring
  have hS2 : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 = (n : ℝ) * (n + 1) * (2 * n + 1) / 6 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast
      ring
  have hz : Filter.Tendsto (fun n : ℕ => 1 / (n : ℝ)) Filter.atTop (nhds 0) := tendsto_const_div_atTop_nhds_zero_nat 1
  have h := (tendsto_const_nhds (x := (1 / 6 : ℝ))).sub ((hz.pow 2).const_mul (1 / 6))
  rw [show (1 / 6 : ℝ) - 1 / 6 * 0 ^ 2 = 1 / 6 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  beta_reduce
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, hS1, hS2]
  first
  | (field_simp; ring)
  | (field_simp; done)
