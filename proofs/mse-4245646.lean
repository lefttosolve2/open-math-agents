import OMAStatements.S_mse_4245646
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4245646.main := by
  intro n hn
  have key : ∀ m : ℕ, ∑ i ∈ Finset.range m, (1 : ℝ) / 3 ^ (i + 1) = (1 - 1 / 3 ^ m) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      field_simp
      ring
  rw [key]
  have : 0 < (1 : ℝ) / 3 ^ n := by positivity
  linarith
