import OMAStatements.S_mo_29586
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_29586.main :=
  fun _ _ _ G _ _ => G.lapMatrix_mulVec_eq_zero_iff_forall_reachable
