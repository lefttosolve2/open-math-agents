import OMAStatements.S_mo_88611
import Mathlib

open OMA.S_mo_88611

theorem OMA.solution : type_of% @OMA.S_mo_88611.main := by
  rintro ⟨L, R, h⟩
  have := h 1 (fun _ => 1)
  simp at this
