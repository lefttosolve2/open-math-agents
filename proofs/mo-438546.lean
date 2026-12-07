import OMAStatements.S_mo_438546

-- Adapted from the Apache-2.0 open batch PR #187411 by xor2k.

open OMA.S_mo_438546

theorem OMA.solution : type_of% @OMA.S_mo_438546.main := by
  intro n d M a b x y ha hb
  constructor
  · simp only [List.map_append, List.prod_append, ha, hb, one_mul]
  · simp only [List.map_append, List.prod_append, ha, mul_one, one_mul]
