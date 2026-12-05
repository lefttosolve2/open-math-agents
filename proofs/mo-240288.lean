import OMAStatements.S_mo_240288
import Mathlib

/-!
This is exactly Dirichlet's approximation theorem as stated in Mathlib,
`Real.exists_int_int_abs_mul_sub_le`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_240288.main := by
  intro ξ n hn
  exact Real.exists_int_int_abs_mul_sub_le ξ hn
