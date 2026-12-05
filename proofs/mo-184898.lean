import OMAStatements.S_mo_184898
import Mathlib

/-!
If a*x+b=0 then b = a*(-x). Conversely if b = a*c then x = -c works.
-/

theorem OMA.solution : type_of% @OMA.S_mo_184898.main := by
  intro a b
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨-x, by linear_combination hx⟩
  · rintro ⟨c, rfl⟩
    exact ⟨-c, by ring⟩
