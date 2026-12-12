import OMAStatements.S_mo_315969
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_315969.main := by
  constructor <;> (unfold OMA.S_mo_315969.f; norm_num)
