import OMAStatements.S_mse_1092128
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1092128.main := by
  have hP : ∀ k : ℕ, 0 < ∏ j ∈ Finset.Icc 1 k, (2 * (j : ℝ) + 1) := fun k => Finset.prod_pos (fun j _ => by positivity)
  have closed : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (k : ℝ) / ∏ j ∈ Finset.Icc 1 k, (2 * (j : ℝ) + 1) = 1 / 2 - 1 / (2 * ∏ j ∈ Finset.Icc 1 n, (2 * (j : ℝ) + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hp := hP n
      rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.prod_Icc_succ_top (by omega)]
      push_cast
      field_simp
      ring
  intro n hn
  rw [closed n]
  have hp := hP n
  have : 0 < 1 / (2 * ∏ j ∈ Finset.Icc 1 n, (2 * (j : ℝ) + 1)) := by positivity
  linarith
