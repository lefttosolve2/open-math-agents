import OMAStatements.S_mo_304295
import Mathlib

-- Finite check over the 64 subsets of Fin 6: exactly {0,1,2}, {3,4,5}, {0,2,4}, {1,3,5}
-- are 3-term progressions with a 3-term progression as complement.

theorem OMA.solution : type_of% @OMA.S_mo_304295.main := by
  decide +kernel
