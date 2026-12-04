import OMAStatements.S_mse_3769643
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3769643.main := by
  intro n
  have e : ∑ i ∈ Finset.Ico n (2 * n), (2 : ℕ) ^ i = 2 ^ n * ∑ i ∈ Finset.range n, (2 : ℕ) ^ i := by
    rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum, show 2 * n - n = n by omega]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add]
  rw [e]
  exact dvd_mul_left _ _
