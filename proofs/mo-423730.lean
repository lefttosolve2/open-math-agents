import OMAStatements.S_mo_423730
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_423730.main := by
  intro R _ D E c hcD hcE hcomm a b d
  unfold OMA.S_mo_423730.bracket
  simp only [Derivation.leibniz, map_sub, hcD, hcE, smul_eq_mul, hcomm, mul_zero, add_zero]
  ring
