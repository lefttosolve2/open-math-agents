import OMAStatements.S_mo_228713
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_228713.main := by
  intro f h x hx
  have h2 : f 2 = f 1 := by
    have := h 1
    simpa using this
  have h4 : f 4 = f 2 := by
    have := h 2
    have e : (2 : ZMod 5) * 2 = 4 := by decide
    rw [e] at this
    exact this
  have h3 : f 3 = f 4 := by
    have := h 4
    have e : (2 : ZMod 5) * 4 = 3 := by decide
    rw [e] at this
    exact this
  fin_cases x
  · exact absurd rfl hx
  · rfl
  · exact h2
  · exact h3.trans (h4.trans h2)
  · exact h4.trans h2
