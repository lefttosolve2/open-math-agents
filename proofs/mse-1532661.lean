import OMAStatements.S_mse_1532661
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1532661.main := by
  rintro ⟨a, b, c, ha, hb, h1, h2⟩
  have key : a ^ 2 * b ^ 2 = 4 * a ^ 2 + 4 * b ^ 2 := by
    calc a ^ 2 * b ^ 2 = (a * b) ^ 2 := by ring
      _ = (2 * c) ^ 2 := by rw [h2]
      _ = 4 * c ^ 2 := by ring
      _ = 4 * (a ^ 2 + b ^ 2) := by rw [h1]
      _ = 4 * a ^ 2 + 4 * b ^ 2 := by ring
  have hab : a ≤ 2 ∨ b ≤ 2 := by
    by_contra h
    push_neg at h
    have h3 : 9 ≤ a ^ 2 := by nlinarith
    have h4 : 9 ≤ b ^ 2 := by nlinarith
    nlinarith [Nat.mul_le_mul_right (b ^ 2) h3, Nat.mul_le_mul_left (a ^ 2) h4]
  rcases hab with h | h
  · interval_cases a <;> nlinarith
  · interval_cases b <;> nlinarith
