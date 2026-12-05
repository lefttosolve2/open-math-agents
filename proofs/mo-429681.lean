import OMAStatements.S_mo_429681
import Mathlib

/-!
Expanding, (2 + 2X - X^2)^2 - (4 + 8X) = X^4 - 4X^3 = X^3 * (X - 4).
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_429681.main := by
  exact ⟨X - 4, by ring⟩
