import OMAStatements.S_mo_358297
import Mathlib

-- The four possible cross-edges: with at least one missing edge there are at
-- most three, and three are attained (e.g. all but the (1,1) edge). A finite
-- check over the 16 Boolean functions.

theorem OMA.solution : type_of% @OMA.S_mo_358297.main := by
  decide
