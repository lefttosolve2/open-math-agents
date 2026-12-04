import OMAStatements.S_mse_3466565
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3466565.main := by
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = 5 * (2 * k + 1) := ⟨m / 10, by omega⟩
  have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
  have e : 12 ^ (5 * (2 * k + 1)) + 9 ^ (5 * (2 * k + 1)) + 8 ^ (5 * (2 * k + 1)) + 6 ^ (5 * (2 * k + 1)) = ((4 ^ 5) ^ (2 * k + 1) + (3 ^ 5) ^ (2 * k + 1)) * ((3 ^ 5) ^ (2 * k + 1) + (2 ^ 5) ^ (2 * k + 1)) := by
    simp only [← pow_mul]
    rw [show (12 : ℕ) = 4 * 3 by norm_num, show (9 : ℕ) = 3 * 3 by norm_num, show (8 : ℕ) = 4 * 2 by norm_num, show (6 : ℕ) = 3 * 2 by norm_num]
    simp only [mul_pow]
    ring
  rw [e]
  have h1 : 181 ∣ (4 ^ 5) ^ (2 * k + 1) + (3 ^ 5) ^ (2 * k + 1) :=
    dvd_trans (by norm_num) (hodd.nat_add_dvd_pow_add_pow (4 ^ 5) (3 ^ 5))
  have h2 : 11 ∣ (3 ^ 5) ^ (2 * k + 1) + (2 ^ 5) ^ (2 * k + 1) :=
    dvd_trans (by norm_num) (hodd.nat_add_dvd_pow_add_pow (3 ^ 5) (2 ^ 5))
  rw [show (1991 : ℕ) = 181 * 11 by norm_num]
  exact mul_dvd_mul h1 h2
