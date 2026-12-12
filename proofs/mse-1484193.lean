import OMAStatements.S_mse_1484193
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1484193.main := by
  have inner : ∀ k : ℕ, (∑ j ∈ Finset.range (k + 1), (4 : ℚ) * 10 ^ j) = 4 * (10 ^ (k + 1) - 1) / 9 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  intro n
  induction n with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_range_succ, ih, inner]; push_cast; ring
