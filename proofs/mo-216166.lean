import OMAStatements.S_mo_216166
import Mathlib

/-!
Direct computation with derivative 1 = 0, derivative X = 1 and derivative X^2 = 2 X.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_216166.main := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [derivative_X, derivative_one]
    ring
  · rw [derivative_X_sq, derivative_X, C_ofNat]
    ring
  · rw [derivative_X_sq, derivative_one, C_ofNat]
    ring
