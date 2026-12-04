import OMAStatements.S_mo_279520
import Mathlib

-- Credit: @Oceanswave

open Polynomial OMA.S_mo_279520

theorem OMA.solution : type_of% @OMA.S_mo_279520.main := by
  have hX2 : derivative (X ^ 2 : ℤ[X]) = 2 * X := by
    rw [show (X : ℤ[X]) ^ 2 = X * X by ring, derivative_mul, derivative_X]
    ring
  have hX3 : derivative (X ^ 3 : ℤ[X]) = 3 * X ^ 2 := by
    rw [show (X : ℤ[X]) ^ 3 = X ^ 2 * X by ring, derivative_mul, hX2, derivative_X]
    ring
  have hX4 : derivative (X ^ 4 : ℤ[X]) = 4 * X ^ 3 := by
    rw [show (X : ℤ[X]) ^ 4 = X ^ 3 * X by ring, derivative_mul, hX3, derivative_X]
    ring
  have dP₁ : derivative P₁ = 1 := by
    simp only [P₁, derivative_sub, derivative_X, derivative_ofNat]
    ring
  have dP₂ : derivative P₂ = 2 * X - 6 := by
    simp only [P₂, derivative_add, derivative_sub, derivative_mul, derivative_X,
      derivative_ofNat, hX2]
    ring
  have dP₃ : derivative P₃ = 6 * X ^ 2 - 42 * X + 84 := by
    simp only [P₃, derivative_add, derivative_sub, derivative_mul, derivative_X,
      derivative_ofNat, hX2, hX3]
    ring
  have dP₄ : derivative P₄ = 24 * X ^ 3 - 276 * X ^ 2 + 1176 * X - 1908 := by
    simp only [P₄, derivative_add, derivative_sub, derivative_mul, derivative_X,
      derivative_ofNat, hX2, hX3, hX4]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dP₂, dP₁, P₁]; ring
  · rw [dP₃, dP₂, P₂]; ring
  · rw [dP₄, dP₃, P₃]; ring
  · intro h
    rw [dP₂, dP₁, P₁] at h
    have h0 := congrArg (Polynomial.eval (0 : ℤ)) h
    simp only [eval_add, eval_sub, eval_mul, eval_X, eval_ofNat, eval_one] at h0
    norm_num at h0
