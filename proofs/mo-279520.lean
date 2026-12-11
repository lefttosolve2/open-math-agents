import OMAStatements.S_mo_279520
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_279520.main := by
  simp only [OMA.S_mo_279520.P₁, OMA.S_mo_279520.P₂, OMA.S_mo_279520.P₃, OMA.S_mo_279520.P₄]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals (first
    | (intro h; have h2 := congrArg (Polynomial.eval 0) h; simp at h2)
    | (simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_X_pow, Polynomial.derivative_X, Polynomial.derivative_ofNat]
       simp only [Nat.cast_ofNat, Polynomial.C_ofNat]
       ring))
