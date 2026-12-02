import OMAStatements.S_mse_1819650
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1819650.main := by
  intro n
  have h2 : ∀ m : ℕ, 6 * ∑ r ∈ Finset.range (m + 1), (r : ℚ) ^ 2 = m * (m + 1) * (2 * m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have h4 : ∀ m : ℕ, 30 * ∑ r ∈ Finset.range (m + 1), (r : ℚ) ^ 4 =
      m * (m + 1) * (2 * m + 1) * (3 * m ^ 2 + 3 * m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have a := h2 n
  have b := h4 n
  linear_combination (1 / 6) * b - ((3 * (n : ℚ) ^ 2 + 3 * n - 1) / 6) * a
