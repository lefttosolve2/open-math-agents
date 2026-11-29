import OMAStatements.S_mse_3385196
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3385196.main := by
  intro S hS k h
  have hS' : (S : ℚ) ≠ 0 := by exact_mod_cast hS.ne'
  have hS2 : (1 + 2 * (S : ℚ)) ≠ 0 := by positivity
  have e : (S : ℚ) / OMA.S_mse_3385196.similarity 1 (2 * S) = 4 * (S : ℚ) ^ 2 / (2 * S + 1) := by
    simp only [OMA.S_mse_3385196.similarity, Nat.gcd_one_left]
    push_cast
    field_simp
    ring
  rw [e, div_eq_iff (by positivity)] at h
  have hk : 4 * S ^ 2 = k * (2 * S + 1) := by exact_mod_cast h
  rcases le_or_gt (2 * S) k with h1 | h1
  · nlinarith [Nat.mul_le_mul_right (2 * S + 1) h1]
  · have h2 : k + 1 ≤ 2 * S := h1
    nlinarith [Nat.mul_le_mul_right (2 * S + 1) h2]
