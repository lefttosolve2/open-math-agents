import OMAStatements.S_mo_279520
import Mathlib

open OMA.S_mo_279520 Polynomial in
-- Differentiate the explicit polynomials; the last claim is seen at X = 0.
theorem OMA.solution : type_of% @OMA.S_mo_279520.main := by
  have d1 : derivative P₁ = 1 := by
    simp [P₁]
  have d2 : derivative P₂ = 2 * X - 6 := by
    simp only [P₂, derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_X,
      derivative_ofNat, derivative_natCast]
    simp; try ring
  have d3 : derivative P₃ = 6 * X ^ 2 - 42 * X + 84 := by
    simp only [P₃, derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_X,
      derivative_ofNat, derivative_natCast]
    simp; try ring
  have d4 : derivative P₄ = 24 * X ^ 3 - 276 * X ^ 2 + 1176 * X - 1908 := by
    simp only [P₄, derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_X,
      derivative_ofNat, derivative_natCast]
    simp; try ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [d2, d1, P₁]; ring
  · rw [d3, d2, P₂]; ring
  · rw [d4, d3, P₃]; ring
  · rw [d2, d1, P₁]
    intro h
    have := congrArg (eval 0) h
    simp at this
