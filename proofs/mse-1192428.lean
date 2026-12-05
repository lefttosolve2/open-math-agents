import OMAStatements.S_mse_1192428
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1192428.main := by
  intro n _
  have key : ∀ m : ℕ, 2 * (Real.sqrt ((m : ℝ) + 1) - 1) ≤ ∑ i ∈ Finset.Icc (1 : ℕ) m, 1 / Real.sqrt i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      push_cast
      have hs2 : Real.sqrt ((m : ℝ) + 1) ^ 2 = (m : ℝ) + 1 := Real.sq_sqrt (by positivity)
      have ht2 : Real.sqrt ((m : ℝ) + 1 + 1) ^ 2 = (m : ℝ) + 1 + 1 := Real.sq_sqrt (by positivity)
      have hs0 : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have step : 2 * (Real.sqrt ((m : ℝ) + 1 + 1) - Real.sqrt ((m : ℝ) + 1)) ≤ 1 / Real.sqrt ((m : ℝ) + 1) := by
        rw [le_div_iff₀ hs0]
        nlinarith [sq_nonneg (Real.sqrt ((m : ℝ) + 1 + 1) - Real.sqrt ((m : ℝ) + 1))]
      linarith
  have h1 := key n
  have h2 : Real.sqrt (n : ℝ) < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_lt_sqrt (Nat.cast_nonneg n) (by linarith)
  linarith
