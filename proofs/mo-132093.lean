import OMAStatements.S_mo_132093
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_132093.main := by
  constructor
  · intro x0 x1 y0 y1
    ring
  · intro a b c d h
    exact ⟨by simpa using h 1 0 1 0, by simpa using h 1 0 0 1,
      by simpa using h 0 1 1 0, by simpa using h 0 1 0 1⟩
