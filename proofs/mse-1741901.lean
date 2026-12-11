import OMAStatements.S_mse_1741901
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1741901.main := by
  intro x y z h h1 h2 h3
  have hz : z = -x - y := by linarith
  subst hz
  rw [div_add_div _ _ h1 h2, div_add_div _ _ (mul_ne_zero h1 h2) h3,
    div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero h1 h2) h3)]
  ring
