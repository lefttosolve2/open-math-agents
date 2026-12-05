import OMAStatements.S_mo_228713
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_228713.main := by
  intro f h x hx
  have h2 : f 2 = f 1 := by simpa using h 1
  have h4 : f 4 = f 2 := by
    have h' := h 2
    have e : (2 : ZMod 5) * 2 = 4 := by decide
    rwa [e] at h'
  have h3 : f 3 = f 4 := by
    have h' := h 4
    have e : (2 : ZMod 5) * 4 = 3 := by decide
    rwa [e] at h'
  have hc : ∀ y : ZMod 5, y ≠ 0 → y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by decide
  rcases hc x hx with rfl | rfl | rfl | rfl
  · rfl
  · exact h2
  · rw [h3, h4, h2]
  · rw [h4, h2]
