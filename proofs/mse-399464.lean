import OMAStatements.S_mse_399464
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_399464.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h2 : ∀ k : ℕ, ((k : ℤ) + 1) * ((m + 1).choose (k + 1) : ℤ) = ((m : ℤ) + 1) * (m.choose k : ℤ) := by
    intro k
    have h := Nat.add_one_mul_choose_eq m k
    have hz : (((m + 1) * m.choose k : ℕ) : ℤ) = (((m + 1).choose (k + 1) * (k + 1) : ℕ) : ℤ) := by rw [h]
    push_cast at hz
    linear_combination -hz
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  rw [Finset.sum_congr rfl (fun k _ => show (-1 : ℤ) ^ (1 + k + 1) * ((1 + k : ℕ) : ℤ) * ((m + 1).choose (1 + k) : ℤ) = ((m : ℤ) + 1) * ((-1) ^ k * (m.choose k : ℤ)) by rw [show 1 + k = k + 1 by omega]; push_cast; linear_combination (-1 : ℤ) ^ k * h2 k)]
  rw [← Finset.mul_sum, show m + 1 + 1 - 1 = m + 1 by omega, Int.alternating_sum_range_choose_of_ne (by omega), mul_zero]
