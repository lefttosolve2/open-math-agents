import OMAStatements.S_mse_3832496
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3832496.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show 4 * (m + 1) - 1 = 4 * m + 3 by omega]
  have e : (7 : ℤ) * 11 ^ (2 * (m + 1) + 1) - 3 ^ (4 * m + 3) = 9317 * 121 ^ m - 27 * 81 ^ m := by
    rw [show (121 : ℤ) = 11 ^ 2 by norm_num, show (81 : ℤ) = 3 ^ 4 by norm_num, ← pow_mul, ← pow_mul]
    ring
  have h1 : (121 : ℤ) ^ m % 10 = 1 := by
    have := (show (121 : ℤ) ≡ 1 [ZMOD 10] by decide).pow m
    rw [one_pow] at this
    exact this
  have h2 : (81 : ℤ) ^ m % 10 = 1 := by
    have := (show (81 : ℤ) ≡ 1 [ZMOD 10] by decide).pow m
    rw [one_pow] at this
    exact this
  rw [e]
  omega
