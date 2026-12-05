import OMAStatements.S_mse_313834
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_313834.main := by
  have key : ∀ n : ℕ, ∑ k ∈ Finset.Icc (1 : ℕ) (n + 1), (1 : ℝ) / Real.sqrt (k : ℝ) > 2 * (Real.sqrt ((n : ℝ) + 1 + 1) - 1) := by
    intro n
    induction n with
    | zero =>
      norm_num <;> nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      push_cast at ih ⊢
      have ht2 : Real.sqrt ((m : ℝ) + 1 + 1) ^ 2 = (m : ℝ) + 1 + 1 := Real.sq_sqrt (by positivity)
      have hu2 : Real.sqrt ((m : ℝ) + 1 + 1 + 1) ^ 2 = (m : ℝ) + 1 + 1 + 1 := Real.sq_sqrt (by positivity)
      have ht : 0 < Real.sqrt ((m : ℝ) + 1 + 1) := Real.sqrt_pos.mpr (by positivity)
      have htu : Real.sqrt ((m : ℝ) + 1 + 1) < Real.sqrt ((m : ℝ) + 1 + 1 + 1) :=
        Real.sqrt_lt_sqrt (by positivity) (by linarith)
      have h1 : 2 * Real.sqrt ((m : ℝ) + 1 + 1 + 1) - 2 * Real.sqrt ((m : ℝ) + 1 + 1) < 1 / Real.sqrt ((m : ℝ) + 1 + 1) := by
        rw [lt_div_iff₀ ht]
        nlinarith [mul_pos (sub_pos.2 htu) (sub_pos.2 htu)]
      linarith
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have h := key j
  push_cast
  linarith
