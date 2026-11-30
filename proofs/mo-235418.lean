import OMAStatements.S_mo_235418
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_235418.main := by
  intro R1 R2 R3 _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact Algebra.IsAlgebraic.trans R1 R2 R3
