import OMAStatements.S_mo_279520
import Mathlib

open OMA.S_mo_279520 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_279520.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Polynomial.funext
    intro r
    simp [P₁, P₂]
    ring
  · apply Polynomial.funext
    intro r
    simp [P₂, P₃]
    ring
  · apply Polynomial.funext
    intro r
    simp [P₃, P₄]
    ring
  · intro h
    have h0 := congrArg (eval 0) h
    simp [P₁, P₂] at h0
