import OMAStatements.S_mo_230748
import Mathlib

-- Evaluate the identity at (0,0), (1,0), (-1,0), (0,1), (0,-1), (1,1) and solve the
-- resulting linear system.

theorem OMA.solution : type_of% @OMA.S_mo_230748.main := by
  intro a b c d e f h
  have h00 := h 0 0
  have h10 := h 1 0
  have h10' := h (-1) 0
  have h01 := h 0 1
  have h01' := h 0 (-1)
  have h11 := h 1 1
  norm_num at h00 h10 h10' h01 h01' h11
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
