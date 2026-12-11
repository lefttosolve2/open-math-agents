import OMAStatements.S_mse_3060904
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3060904.main := by
  intro a q n
  have e2 : ∑ i ∈ Finset.range (2 * n), a * q ^ i = ∑ i ∈ Finset.range n, a * q ^ i + q ^ n * ∑ i ∈ Finset.range n, a * q ^ i := by
    rw [show 2 * n = n + n by ring, Finset.sum_range_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have e3 : ∑ i ∈ Finset.range (3 * n), a * q ^ i = ∑ i ∈ Finset.range (2 * n), a * q ^ i + q ^ (2 * n) * ∑ i ∈ Finset.range n, a * q ^ i := by
    rw [show 3 * n = 2 * n + n by ring, Finset.sum_range_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [e3, e2]
  ring
