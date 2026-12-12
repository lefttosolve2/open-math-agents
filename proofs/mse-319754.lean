import OMAStatements.S_mse_319754
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_319754.main := by
  intro w _ n
  have h : ∀ m : ℕ, 1 + ∑ k ∈ Finset.range m, (∏ j ∈ Finset.range k, (1 + w j)) * w k = ∏ k ∈ Finset.range m, (1 + w k) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.prod_range_succ, ← ih]
      ring
  exact (h n).le
