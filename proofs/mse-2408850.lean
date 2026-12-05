import OMAStatements.S_mse_2408850
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2408850.main := by
  intro n
  have e1 : (∑ k ∈ Finset.range (n + 1), (n ^ 2 + k)) = (n + 1) * n ^ 2 + ∑ k ∈ Finset.range (n + 1), k := by
    first | rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul] | (simp [Finset.sum_add_distrib]; ring)
  have e2 : (∑ k ∈ Finset.range n, (n ^ 2 + n + 1 + k)) = n * (n ^ 2 + n + 1) + ∑ k ∈ Finset.range n, k := by
    first | rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul] | (simp [Finset.sum_add_distrib]; ring)
  rw [e1, e2, Finset.sum_range_succ]
  ring
