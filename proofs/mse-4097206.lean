import OMAStatements.S_mse_4097206
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4097206.main := by
  intro n P₁ P₂ h1 h2 h
  have E : P₂ + P₂ = P₁ * P₂ + P₂ * P₁ := by
    have h' := h
    simp only [sub_mul, mul_sub, h1, h2] at h'
    rw [← sub_eq_zero]
    rw [← sub_eq_zero] at h'
    rw [← h']
    abel
  have L : P₁ * P₂ = P₁ * P₂ * P₁ := by
    have h' := congrArg (P₁ * ·) E
    simp only [mul_add, ← mul_assoc, h1] at h'
    exact add_left_cancel h'
  have R : P₂ * P₁ = P₁ * (P₂ * P₁) := by
    have h' := congrArg (· * P₁) E
    simp only [add_mul, mul_assoc, h1] at h'
    exact add_right_cancel h'
  have comm : P₁ * P₂ = P₂ * P₁ := by
    rw [L, R, mul_assoc]
  have F : P₂ + P₂ = P₁ * P₂ + P₁ * P₂ := by
    rw [E, ← comm]
  have G : (2 : ℂ) • P₂ = (2 : ℂ) • (P₁ * P₂) := by
    rw [two_smul, two_smul, F]
  have G' : P₂ = P₁ * P₂ := smul_right_injective _ (two_ne_zero) G
  rintro y ⟨v, rfl⟩
  exact ⟨P₂.mulVec v, by rw [Matrix.mulVec_mulVec, ← G']⟩
