import OMAStatements.S_mse_1049903
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1049903.main := by
  intro n
  have e : (∑ i ∈ Finset.range (n + 1), 10 ^ i) = 10 * (∑ i ∈ Finset.range n, 10 ^ i) + 1 := by
    rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [e]
  rw [show 10 * (∑ i ∈ Finset.range n, 10 ^ i) + 1 + (5 * ∑ i ∈ Finset.range n, 10 ^ i) ^ 2 = (5 * (∑ i ∈ Finset.range n, 10 ^ i) + 1) * (5 * (∑ i ∈ Finset.range n, 10 ^ i) + 1) by ring]
  exact Nat.sqrt_eq _
