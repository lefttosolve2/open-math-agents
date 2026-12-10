import OMAStatements.S_mo_279520
import Mathlib
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_279520.main := by
  simp only [OMA.S_mo_279520.P₁, OMA.S_mo_279520.P₂, OMA.S_mo_279520.P₃, OMA.S_mo_279520.P₄]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [derivative_add, derivative_sub, derivative_mul,
      derivative_X_pow, derivative_X, derivative_ofNat,
      map_ofNat]
    simp only [C_eq_natCast, map_natCast, Nat.cast_ofNat, map_ofNat, C_ofNat]
    ring
  · simp only [derivative_add, derivative_sub, derivative_mul,
      derivative_X_pow, derivative_X, derivative_ofNat,
      map_ofNat]
    simp only [C_eq_natCast, map_natCast, Nat.cast_ofNat, map_ofNat, C_ofNat]
    ring
  · simp only [derivative_add, derivative_sub, derivative_mul,
      derivative_X_pow, derivative_X, derivative_ofNat,
      map_ofNat]
    simp only [C_eq_natCast, map_natCast, Nat.cast_ofNat, map_ofNat, C_ofNat]
    ring
  · intro h
    have h2 := congrArg (eval 0) h
    simp at h2
    

