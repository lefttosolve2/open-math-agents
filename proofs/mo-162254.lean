import OMAStatements.S_mo_162254
import Mathlib
open OMA.S_mo_162254

theorem OMA.solution : type_of% @OMA.S_mo_162254.main := by
  simp only [Fin.sum_univ_two, Fin.forall_fin_two, jumpX, jumpK₁,
    jumpK₂, terminalV₁, terminalV₂]
  norm_num
