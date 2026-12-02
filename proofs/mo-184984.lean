import OMAStatements.S_mo_184984
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_184984.main :=
  fun _ _ _ G _ => SimpleGraph.posSemidef_lapMatrix ℝ G
