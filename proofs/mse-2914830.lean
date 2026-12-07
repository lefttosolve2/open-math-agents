import OMAStatements.S_mse_2914830
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2914830.main := by
  have aux : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (k : ℝ) / 2 ^ k = 2 - ((n : ℝ) + 2) / 2 ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ]
      push_cast
      field_simp
      ring
  intro n
  rw [aux]
  have : 0 < ((n : ℝ) + 2) / 2 ^ n := by positivity
  linarith
