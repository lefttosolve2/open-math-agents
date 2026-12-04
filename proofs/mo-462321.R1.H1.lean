import OMAReductions.R_mo_462321_R1
import Mathlib

open OMA.S_mo_462321 in
theorem OMA.solution : OMA.R_mo_462321_R1.H1 := by
  intro h
  apply Function.Injective.nat_tendsto_atTop
  intro i j hij
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact h i j hlt hij
  · exact h j i hlt hij.symm
