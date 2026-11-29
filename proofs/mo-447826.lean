import OMAStatements.S_mo_447826
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_447826.main := by
  unfold OMA.S_mo_447826.alpha OMA.S_mo_447826.beta OMA.S_mo_447826.gamma OMA.S_mo_447826.delta
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel
