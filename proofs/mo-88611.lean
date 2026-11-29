import OMAStatements.S_mo_88611
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_88611.main := by
  rintro ⟨L, R, h⟩
  have := h 0 (fun _ => 1)
  simp at this
