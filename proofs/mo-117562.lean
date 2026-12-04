import OMAStatements.S_mo_117562
import Mathlib

-- The transposition graph on S_2 is K_2 and on S_3 it is K_{3,3}: two
-- permutations of Fin 3 are adjacent exactly when their signs differ. A
-- finite check over the 2 resp. 6 permutations. `Adj` is unfolded first so
-- that instance synthesis sees the bare existentials.

set_option maxRecDepth 8000 in
theorem OMA.solution : type_of% @OMA.S_mo_117562.main := by
  unfold OMA.S_mo_117562.Adj
  decide
