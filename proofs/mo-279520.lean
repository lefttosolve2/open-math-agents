import OMAStatements.S_mo_279520
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_279520.main := by

  unfold OMA.S_mo_279520.P₁ OMA.S_mo_279520.P₂ OMA.S_mo_279520.P₃ OMA.S_mo_279520.P₄
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Polynomial.derivative_X_pow]
    ring
  · simp [Polynomial.derivative_X_pow]
    ring
  · simp [Polynomial.derivative_X_pow]
    ring
  · intro h
    have h2 := congrArg (Polynomial.eval 0) h
    simp [Polynomial.derivative_X_pow] at h2
