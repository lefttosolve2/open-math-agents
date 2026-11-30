import OMAStatements.S_mo_279520
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring

-- Problem: the sign in the recurrence for Cipolla's polynomials (MathOverflow 279520)
-- Proof: differentiate and compare coefficients with ring; for the + version evaluate at 0
-- (-6 against -2).

open Polynomial OMA.S_mo_279520 in
theorem OMA.solution : type_of% @OMA.S_mo_279520.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [P₁, P₂, derivative_add, derivative_sub, derivative_mul, derivative_X_pow,
      derivative_X, derivative_ofNat, map_ofNat, Nat.cast_ofNat]
    ring
  · simp only [P₂, P₃, derivative_add, derivative_sub, derivative_mul, derivative_X_pow,
      derivative_X, derivative_ofNat, map_ofNat, Nat.cast_ofNat]
    ring
  · simp only [P₃, P₄, derivative_add, derivative_sub, derivative_mul, derivative_X_pow,
      derivative_X, derivative_ofNat, map_ofNat, Nat.cast_ofNat]
    ring
  · intro h
    have h0 := congrArg (eval 0) h
    simp only [P₁, P₂, derivative_add, derivative_sub, derivative_mul, derivative_X_pow,
      derivative_X, derivative_ofNat] at h0
    simp at h0
