import OMAStatements.S_mo_315969
import Mathlib

-- Both values are exact rational computations.

theorem OMA.solution : type_of% @OMA.S_mo_315969.main := by
  constructor <;> norm_num [OMA.S_mo_315969.f]
