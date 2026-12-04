import OMAStatements.S_mo_430644
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_430644.main := by
  intro R _ a b c d
  simp [Matrix.det_fin_three]
  ring
