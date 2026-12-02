import OMAStatements.S_mo_423730
import Mathlib

open OMA.S_mo_423730 in
theorem OMA.solution : type_of% @OMA.S_mo_423730.main := by
  intro R _ D E c hcD hcE hcomm a b d
  simp only [bracket, map_sub, map_add, Derivation.leibniz, smul_eq_mul, hcD, hcE, hcomm,
    mul_zero, add_zero, zero_add]
  ring
