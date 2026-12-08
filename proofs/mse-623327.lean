import OMAStatements.S_mse_623327
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_623327.main := by
  have key : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 5 / 3 - 2 / (2 * (n : ℝ) + 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [Finset.Icc_self, Finset.sum_singleton]
      norm_num
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      push_cast
      have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hstep : (1 : ℝ) / ((m : ℝ) + 1) ^ 2 ≤ 2 / (2 * (m : ℝ) + 1) - 2 / (2 * ((m : ℝ) + 1) + 1) := by
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith [ih, hstep]
  intro n hn
  have h1 := key n hn
  have h2 : (0 : ℝ) < 2 / (2 * (n : ℝ) + 1) := by positivity
  linarith
