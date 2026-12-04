import OMAStatements.S_mo_423730
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_423730.main := by
  intro R _ D E c hcD hcE hcomm a b d
  simp only [OMA.S_mo_423730.bracket, Derivation.leibniz, map_sub, smul_eq_mul, hcD, hcE, hcomm,
    mul_zero, zero_mul, add_zero, zero_add]
  ring
