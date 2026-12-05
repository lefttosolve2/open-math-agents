import OMAStatements.S_mo_195174
import Mathlib

/-!
This is Dirichlet's approximation theorem in the form proved in Mathlib.
-/

theorem OMA.solution : type_of% @OMA.S_mo_195174.main := by
  exact fun _ hξ => Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hξ
