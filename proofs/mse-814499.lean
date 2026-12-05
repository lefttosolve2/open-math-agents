import OMAStatements.S_mse_814499
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_814499.main := by
  intro n A B hA _ hAB hB5
  have h1 : ∀ m : ℕ, A ^ m * B = B * A ^ (2 * m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hAB, Matrix.mul_assoc, ← pow_add,
        show 2 + 2 * m = 2 * (m + 1) by ring]
  have h2 : ∀ k : ℕ, A * B ^ k = B ^ k * A ^ (2 ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc A * B ^ (k + 1) = A * B ^ k * B := by rw [pow_succ, Matrix.mul_assoc]
        _ = B ^ k * A ^ (2 ^ k) * B := by rw [ih]
        _ = B ^ k * (A ^ (2 ^ k) * B) := by rw [Matrix.mul_assoc]
        _ = B ^ k * (B * A ^ (2 * 2 ^ k)) := by rw [h1]
        _ = B ^ (k + 1) * A ^ (2 ^ (k + 1)) := by
          rw [← Matrix.mul_assoc, ← pow_succ, pow_succ 2 k, mul_comm (2 ^ k) 2]
  have h3 : A = A ^ 32 := by
    have h4 := h2 5
    rw [hB5, Matrix.mul_one, Matrix.one_mul, show (2 : ℕ) ^ 5 = 32 by norm_num] at h4
    exact h4
  have h4 : A * A ^ 31 = A * 1 := by
    rw [Matrix.mul_one, ← pow_succ']
    exact h3.symm
  have hAi : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
  calc A ^ 31 = A⁻¹ * A * A ^ 31 := by rw [hAi, Matrix.one_mul]
    _ = A⁻¹ * (A * A ^ 31) := Matrix.mul_assoc _ _ _
    _ = A⁻¹ * (A * 1) := by rw [h4]
    _ = 1 := by rw [Matrix.mul_one, hAi]
