import OMAStatements.S_mse_2786213
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2786213.main := by
  intro n
  have h : (Polynomial.X + 1 : Polynomial ℤ) ∣ Polynomial.X ^ (2 * n + 1) + 1 ^ (2 * n + 1) :=
    Odd.add_dvd_pow_add_pow _ _ ⟨n, rfl⟩
  rw [one_pow] at h
  have e1 : (Polynomial.X ^ 2 + 2 * Polynomial.X + 1 : Polynomial ℤ) = (Polynomial.X + 1) ^ 2 := by ring
  have e2 : (Polynomial.X ^ (2 * (2 * n + 1)) + 2 * Polynomial.X ^ (2 * n + 1) + 1 : Polynomial ℤ) = (Polynomial.X ^ (2 * n + 1) + 1) ^ 2 := by ring
  rw [e1, e2]
  exact pow_dvd_pow_of_dvd h 2
