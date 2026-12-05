import OMAStatements.S_mo_235203
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_235203.main := by
  refine ⟨fun a => ?_, fun z => ⟨fun h => ?_, fun hz a u hu => by rw [hz, mul_zero, add_zero]; exact hu⟩⟩
  · apply Ne.isUnit
    intro h
    have := congrArg Complex.re h
    simp at this
  · by_contra hz
    have := h 1 (-z) (Ne.isUnit (neg_ne_zero.mpr hz))
    simp at this
