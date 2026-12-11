import OMAStatements.S_mse_527549
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_527549.main := by
  intro n
  have key : ∀ m : ℕ, ∑ i ∈ Finset.range m, ((i : ℚ) + 1) / 2 ^ (i + 1) = 2 - ((m : ℚ) + 2) / 2 ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  rw [key n]
  have : 0 ≤ ((n : ℚ) + 2) / 2 ^ n := by positivity
  linarith
