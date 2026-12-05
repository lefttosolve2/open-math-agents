import OMAStatements.S_mse_2627662
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2627662.main := by
  intro n
  have geo : ∀ k : ℕ, 10 ^ k = 9 * (∑ i ∈ Finset.range k, 10 ^ i) + 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ, ih]
      ring
  have hsplit : ∑ i ∈ Finset.range (2 * n), 10 ^ i =
      (∑ i ∈ Finset.range n, 10 ^ i) + 10 ^ n * ∑ i ∈ Finset.range n, 10 ^ i := by
    rw [two_mul, Finset.sum_range_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add]
  rw [hsplit, geo n]
  generalize ∑ i ∈ Finset.range n, 10 ^ i = S
  refine ⟨3 * S, ?_⟩
  have e1 : S + (9 * S + 1) * S = 9 * (S * S) + 2 * S := by ring
  have e2 : 3 * S * (3 * S) = 9 * (S * S) := by ring
  rw [e1, e2]
  omega
