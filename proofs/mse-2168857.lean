import OMAStatements.S_mse_2168857
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2168857.main := by
  have h : ∀ n : ℕ, ∑ k ∈ Finset.Icc 2 n, ((k : ℚ) ^ 2 - 1) = 1 / 6 * (n : ℚ) * ((n : ℚ) - 1) * (2 * (n : ℚ) + 5) := by
    intro n
    induction n with
    | zero =>
      rw [Finset.Icc_eq_empty (by norm_num)]
      norm_num
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [Finset.Icc_eq_empty (by norm_num)]
        norm_num
      · rw [Finset.sum_Icc_succ_top (by omega), ih]
        push_cast
        ring
  intro n _
  exact h n
