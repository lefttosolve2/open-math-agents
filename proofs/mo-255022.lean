import OMAStatements.S_mo_255022
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #192159 by xor2k.

theorem OMA.solution : type_of% @OMA.S_mo_255022.main := by
  intro p q x y z h1 h2
  refine ⟨?_, by ring⟩
  unfold OMA.S_mo_255022.S
  rw [show q*y*x = q*x*y by ring]
  field_simp
