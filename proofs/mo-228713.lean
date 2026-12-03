import OMAStatements.S_mo_228713
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_228713.main := by
  intro f hf x hx
  have h2 : f 2 = f 1 := by simpa using hf 1
  have h4 : f 4 = f 2 := by
    have := hf 2; rw [show (2:ZMod 5) * 2 = 4 by decide] at this; exact this
  have h3 : f 3 = f 4 := by
    have := hf 4; rw [show (2:ZMod 5) * 4 = 3 by decide] at this; exact this
  have hc : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by revert x; decide
  rcases hc with rfl | rfl | rfl | rfl
  · rfl
  · exact h2
  · rw [h3, h4, h2]
  · rw [h4, h2]
