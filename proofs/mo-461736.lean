import OMAStatements.S_mo_461736
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_461736.main := by
  intro K _ _ x y B hy hcurve
  rw [div_pow, div_eq_iff (pow_ne_zero 2 (mul_ne_zero two_ne_zero hy))]
  constructor
  · intro h; linear_combination (-1) * h + (-12 * x) * hcurve
  · intro h; linear_combination (-1) * h + (-12 * x) * hcurve
