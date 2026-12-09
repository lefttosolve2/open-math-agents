import OMAStatements.S_mse_2432196
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2432196.main := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, (2 * (i : ℚ) - 1) ^ 2 = (n : ℚ) * (2 * (n : ℚ) - 1) * (2 * (n : ℚ) + 1) / 3 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast
      ring
  intro n _
  exact h n
