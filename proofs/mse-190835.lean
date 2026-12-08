import OMAStatements.S_mse_190835
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_190835.main := by
  have hs : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ 2 = ((n : ℝ) - 1) * n * (2 * n - 1) / 6 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, ih]
      push_cast
      ring
  have hy : Filter.Tendsto (fun n : ℕ => 1 / (n : ℝ)) Filter.atTop (nhds 0) := tendsto_const_div_atTop_nhds_zero_nat 1
  have hg : Filter.Tendsto (fun n : ℕ => (1 / 3 : ℝ) - (1 / 2) * (1 / (n : ℝ)) + (1 / 6) * (1 / (n : ℝ)) ^ 2) Filter.atTop
      (nhds ((1 / 3 : ℝ) - (1 / 2) * 0 + (1 / 6) * 0 ^ 2)) :=
    (tendsto_const_nhds.sub (hy.const_mul _)).add ((hy.pow 2).const_mul _)
  have e : (1 / 3 : ℝ) - (1 / 2) * 0 + (1 / 6) * 0 ^ 2 = 1 / 3 := by norm_num
  rw [e] at hg
  refine hg.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [hs n hn]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  first
  | (field_simp; ring)
  | field_simp
