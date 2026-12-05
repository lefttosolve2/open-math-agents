import OMAStatements.S_mo_216166
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_216166.main := by
  dsimp only
  refine ⟨by simp, by simp; ring, by simp; ring⟩
