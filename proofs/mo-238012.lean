import OMAStatements.S_mo_238012
import Mathlib

-- Sums of three pairwise distinct determinant-one 2 x 2 matrices over ZMod 2:
-- exactly the non-invertible matrices. A finite check over the 16 matrices,
-- each searching the 6^3 triples from SL(2, ZMod 2).

theorem OMA.solution : type_of% @OMA.S_mo_238012.main := by
  decide
