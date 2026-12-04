import OMAStatements.S_mo_299522
import Mathlib

open OMA.S_mo_299522 in
-- A finite check over the 512 Boolean 3x3 tables.
theorem OMA.solution : type_of% @OMA.S_mo_299522.main := by
  unfold triangles
  decide +kernel
