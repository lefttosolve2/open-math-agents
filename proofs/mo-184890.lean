import OMAStatements.S_mo_184890
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_184890.main :=
  fun E _ _ _ => exists_hilbertBasis ℝ E
