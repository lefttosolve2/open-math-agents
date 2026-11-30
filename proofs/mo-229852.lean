-- Adapted from lefttosolve2/open-math-agents#94115 (Apache-2.0); modified.
import OMAStatements.S_mo_229852
import Mathlib

open OMA.S_mo_229852

theorem OMA.solution : type_of% @OMA.S_mo_229852.main := by
  unfold sign
  decide +kernel
