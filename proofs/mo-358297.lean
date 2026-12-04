import OMAStatements.S_mo_358297
import Mathlib

open OMA.S_mo_358297 in
-- A finite statement about the 16 Boolean 2x2 tables; decided by evaluation.
theorem OMA.solution : type_of% @OMA.S_mo_358297.main := by
  unfold edgeCount
  constructor
  · decide +kernel
  · exact ⟨fun i j => !(i == 0 && j == 0), by decide +kernel⟩
