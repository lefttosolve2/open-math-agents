import OMAStatements.S_mse_395979
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_395979.main := by
  have key : ∀ n : ℕ, ∑ k ∈ Finset.Icc (1 : ℕ) (n + 1), (1 : ℝ) / Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt ((n : ℝ) + 1) - 1 := by
    intro n
    induction n with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      push_cast at ih ⊢
      have hs2 : Real.sqrt ((m : ℝ) + 1) ^ 2 = (m : ℝ) + 1 := Real.sq_sqrt (by positivity)
      have ht2 : Real.sqrt ((m : ℝ) + 1 + 1) ^ 2 = (m : ℝ) + 1 + 1 := Real.sq_sqrt (by positivity)
      have ht : 0 < Real.sqrt ((m : ℝ) + 1 + 1) := Real.sqrt_pos.mpr (by positivity)
      have hs0 : 0 ≤ Real.sqrt ((m : ℝ) + 1) := Real.sqrt_nonneg _
      have h1 : 1 / Real.sqrt ((m : ℝ) + 1 + 1) ≤ 2 * Real.sqrt ((m : ℝ) + 1 + 1) - 2 * Real.sqrt ((m : ℝ) + 1) := by
        rw [div_le_iff₀ ht]
        nlinarith [sq_nonneg (Real.sqrt ((m : ℝ) + 1 + 1) - Real.sqrt ((m : ℝ) + 1))]
      linarith
  have h := key 99
  have hv : Real.sqrt (((99 : ℕ) : ℝ) + 1) = 10 := by
    rw [show ((99 : ℕ) : ℝ) + 1 = 10 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [hv] at h
  have h' : ∑ k ∈ Finset.Icc (1 : ℕ) 100, (1 : ℝ) / Real.sqrt (k : ℝ) ≤ 2 * 10 - 1 := by
    first
    | exact h
    | simpa using h
  linarith
