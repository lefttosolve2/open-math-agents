import OMAStatements.S_mo_458321
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #192159 by xor2k.

theorem OMA.solution : type_of% @OMA.S_mo_458321.main := by
  intro x lo hi h1 h2
  constructor
  · intro h; refine ⟨by linarith, h2, by ring⟩
  · intro h; refine ⟨h1, by linarith, by ring⟩
