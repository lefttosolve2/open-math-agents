import OMAStatements.S_mse_653530
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_653530.main := by
  intro n hn
  have key : ∀ m : ℕ, 1 ≤ m → ∑ k ∈ Finset.Icc (1 : ℕ) m, 1 / Real.sqrt k ≤ 2 * Real.sqrt m - 1 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      push_cast
      have hs2 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (by positivity)
      have ht2 : Real.sqrt ((m : ℝ) + 1) ^ 2 = (m : ℝ) + 1 := Real.sq_sqrt (by positivity)
      have ht0 : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have hs0 : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
      have step : 1 / Real.sqrt ((m : ℝ) + 1) ≤ 2 * Real.sqrt ((m : ℝ) + 1) - 2 * Real.sqrt (m : ℝ) := by
        rw [div_le_iff₀ ht0]
        nlinarith [sq_nonneg (Real.sqrt ((m : ℝ) + 1) - Real.sqrt (m : ℝ))]
      linarith
  have h := key n hn
  linarith
