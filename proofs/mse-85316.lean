import OMAStatements.S_mse_85316
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_85316.main := by
  intro n _
  have key : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, 1 / ((k : ℝ) ^ 2 + 3 * k + 1) ≤ 5 / 8 - 1 / ((m : ℝ) + 8 / 5) := by
    intro m
    induction m with
    | zero => norm_num
    | succ j ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      push_cast
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have step : 1 / (((j : ℝ) + 1) ^ 2 + 3 * ((j : ℝ) + 1) + 1) ≤ 1 / ((j : ℝ) + 8 / 5) - 1 / ((j : ℝ) + 1 + 8 / 5) := by
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  have h1 := key n
  have h2 : 0 < 1 / ((n : ℝ) + 8 / 5) := by positivity
  linarith
