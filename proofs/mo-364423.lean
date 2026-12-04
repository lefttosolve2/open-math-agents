import OMAStatements.S_mo_364423
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_364423.main := by
  intro n A hA x y
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hA, one_mulVec]
