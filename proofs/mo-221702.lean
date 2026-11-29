import OMAStatements.S_mo_221702
import Mathlib

private theorem invtwo : (2 : ZMod 17)⁻¹ = 9 := by
  exact ZMod.inv_eq_of_mul_eq_one 17 2 9 (by decide)

theorem OMA.solution : type_of% @OMA.S_mo_221702.main := by
  unfold OMA.S_mo_221702.fp OMA.S_mo_221702.valueSet
  simp only [invtwo]
  decide
