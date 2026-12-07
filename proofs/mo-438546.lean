import OMAStatements.S_mo_438546
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_438546.main := by
  intro n d M a b x y ha hb
  constructor
  · simpa [List.map_append, List.prod_append, ha, hb]
  · simp [List.map_append, List.prod_append, ha, mul_assoc]
