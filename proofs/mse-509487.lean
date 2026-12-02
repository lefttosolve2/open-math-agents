import OMAStatements.S_mse_509487
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_509487.main := by
  intro n
  have h := add_pow (2 : ℕ) 1 n
  simp only [one_pow, mul_one] at h
  have e : (2 + 1 : ℕ) = 3 := rfl
  rw [e] at h
  rw [h]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _
