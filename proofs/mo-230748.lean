import OMAStatements.S_mo_230748
import Mathlib

open OMA.S_mo_230748


theorem OMA.solution : type_of% @OMA.S_mo_230748.main := by
  intro a b c d e f h
  have h0 := h 0 0
  have h1 := h 1 0
  have h2 := h (-1) 0
  have h3 := h 0 1
  have h4 := h 0 (-1)
  have h5 := h 1 1
  norm_num at h0 h1 h2 h3 h4 h5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
