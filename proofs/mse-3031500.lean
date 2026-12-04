import OMAStatements.S_mse_3031500
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3031500.main := by
  intro n
  have h1 : ∀ k, ∑ r ∈ Finset.range (k + 1), k.choose r * n.choose k = 2 ^ k * n.choose k := by
    intro k
    rw [← Finset.sum_mul, Nat.sum_range_choose]
  simp_rw [h1]
  rw [show (3 : ℕ) ^ n = (2 + 1) ^ n by norm_num, add_pow]
  simp
