import OMAStatements.S_mo_437164
import Mathlib.LinearAlgebra.JordanChevalley

theorem OMA.solution : type_of% @OMA.S_mo_437164.main := by
  intro n f
  exact f.exists_isNilpotent_isSemisimple
