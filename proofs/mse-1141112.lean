import OMAStatements.S_mse_1141112
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1141112.main := by
  have hsum : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 4
      = (n : ℝ) * (n + 1) * (2 * n + 1) * (3 * (n : ℝ) ^ 2 + 3 * n - 1) / 30 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hz : Filter.Tendsto (fun n : ℕ => 1 / (n : ℝ)) Filter.atTop (nhds 0) := tendsto_const_div_atTop_nhds_zero_nat 1
  have h := (((tendsto_const_nhds (x := (1 / 5 : ℝ))).add (hz.const_mul (1 / 2))).add
    ((hz.pow 2).const_mul (1 / 3))).sub ((hz.pow 4).const_mul (1 / 30))
  rw [show (1 / 5 : ℝ) + 1 / 2 * 0 + 1 / 3 * 0 ^ 2 - 1 / 30 * 0 ^ 4 = 1 / 5 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  beta_reduce
  rw [hsum n]
  first
  | (field_simp; ring)
  | (field_simp; done)
