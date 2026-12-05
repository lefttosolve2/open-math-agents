import OMAStatements.S_mse_708803
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_708803.main := by
  intro R _
  have h : (Polynomial.X - Polynomial.C (0 : R) : Polynomial R) = Polynomial.X := by simp
  have e := (Polynomial.quotientSpanXSubCAlgEquiv (0 : R)).toRingEquiv
  rw [h] at e
  exact ⟨e⟩
