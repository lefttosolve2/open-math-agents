import OMAStatements.S_mse_485916
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_485916.main := by
  have hs : ∀ n : ℕ, ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  intro m n
  rw [hs n, pow_mul]
