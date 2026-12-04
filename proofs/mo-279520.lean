import OMAStatements.S_mo_279520
import Mathlib
open Polynomial OMA.S_mo_279520 in
theorem OMA.solution : type_of% @OMA.S_mo_279520.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [P₁, P₂, derivative_sub, derivative_add, derivative_X_pow, derivative_mul,
      derivative_X, derivative_ofNat, derivative_C]
    simp only [Nat.cast_ofNat, map_ofNat, Polynomial.C_eq_natCast, eq_intCast, Int.cast_ofNat]
    ring
  · simp only [P₂, P₃, derivative_sub, derivative_add, derivative_X_pow, derivative_mul,
      derivative_X, derivative_ofNat, derivative_C]
    simp only [Nat.cast_ofNat, map_ofNat, Polynomial.C_eq_natCast, eq_intCast, Int.cast_ofNat]
    ring
  · simp only [P₃, P₄, derivative_sub, derivative_add, derivative_X_pow, derivative_mul,
      derivative_X, derivative_ofNat, derivative_C]
    simp only [Nat.cast_ofNat, map_ofNat, Polynomial.C_eq_natCast, eq_intCast, Int.cast_ofNat]
    ring
  · intro h
    have := congrArg (eval 0) h
    simp [P₁, P₂] at this
