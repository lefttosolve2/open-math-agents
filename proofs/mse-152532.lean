import OMAStatements.S_mse_152532
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_152532.main := by
  rintro p hp ⟨C, hC⟩
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
  have hb1 : (1 : ℝ) ≤ max C 1 + 1 := by linarith [le_max_right C 1]
  have hbC : C < max C 1 + 1 := by linarith [le_max_left C 1]
  have h := hC (max C 1 + 1 + 1) (max C 1 + 1) (by linarith) (by linarith)
  rw [show max C 1 + 1 + 1 - (max C 1 + 1) = 1 by ring, one_pow, mul_one] at h
  have hk : (max C 1 + 1) ^ k ≤ (max C 1 + 1 + 1) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
  have hk1 : 1 ≤ (max C 1 + 1) ^ k := one_le_pow₀ hb1
  have e : (max C 1 + 1 + 1) ^ (k + 2) - (max C 1 + 1) ^ (k + 2) =
      (max C 1 + 1 + 1) ^ k * (max C 1 + 1 + 1) ^ 2 - (max C 1 + 1) ^ k * (max C 1 + 1) ^ 2 := by ring
  rw [e] at h
  nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg (max C 1 + 1 + 1)),
    mul_le_mul_of_nonneg_right hk1 (by linarith : (0 : ℝ) ≤ 2 * (max C 1 + 1) + 1)]
