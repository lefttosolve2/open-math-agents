import OMAStatements.S_mo_421014
import Mathlib

/-! The Riemann zeta function vanishes at the negative even integers `-2 (n + 1)`. -/

theorem OMA.solution : type_of% @OMA.S_mo_421014.main := by
  intro n
  rw [riemannZeta_neg_two_mul_nat_add_one, mul_zero]
