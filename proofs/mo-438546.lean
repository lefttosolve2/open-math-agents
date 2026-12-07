import OMAStatements.S_mo_438546
import Mathlib

/-!
# Proof of MO 438546: Identity words and elimination for matrix products

By `List.map_append` and `List.prod_append`, `((a ++ b).map M).prod = 1 * 1 = 1` and
`((x ++ a ++ y).map M).prod = (x.map M).prod * 1 * (y.map M).prod = ((x ++ y).map M).prod`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_438546.main := by
  intro n d M a b x y ha hb
  constructor
  · simp [List.map_append, List.prod_append, ha, hb]
  · simp [List.map_append, List.prod_append, ha]
