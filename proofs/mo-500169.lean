import OMAStatements.S_mo_500169
import Mathlib

open OMA.S_mo_500169

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_500169.main := by
  intro p hp hprime h2
  interval_cases p <;> first
    | (exfalso; revert hprime; decide +kernel)
    | (exact absurd rfl h2)
    | (simp only [H, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel)
