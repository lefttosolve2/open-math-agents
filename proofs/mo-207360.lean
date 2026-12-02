import OMAStatements.S_mo_207360
import Mathlib

/-!
A direct application of the corresponding Mathlib theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_207360.main := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_two]; norm_num
