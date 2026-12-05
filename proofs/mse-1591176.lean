import OMAStatements.S_mse_1591176
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1591176.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ k ih =>
    have h3 : (3 : ℤ) ∣ 2 ^ 3 ^ k + 1 := (dvd_pow_self 3 (by omega)).trans ih
    obtain ⟨d, hd⟩ := h3
    have h3' : (3 : ℤ) ∣ (2 ^ 3 ^ k) ^ 2 - 2 ^ 3 ^ k + 1 := by
      have e2 : (2 : ℤ) ^ 3 ^ k = 3 * d - 1 := by linarith
      rw [e2]
      exact ⟨3 * d ^ 2 - 3 * d + 1, by ring⟩
    have e : (2 : ℤ) ^ 3 ^ (k + 1) + 1 = (2 ^ 3 ^ k + 1) * ((2 ^ 3 ^ k) ^ 2 - 2 ^ 3 ^ k + 1) := by
      rw [show 3 ^ (k + 1) = 3 ^ k * 3 by ring, pow_mul]
      ring
    rw [e, show (3 : ℤ) ^ (k + 1 + 1) = 3 ^ (k + 1) * 3 by ring]
    exact mul_dvd_mul ih h3'
