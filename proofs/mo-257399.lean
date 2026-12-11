import OMAStatements.S_mo_257399
import Mathlib
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257399.main) := fun h => by
  unfold OMA.S_mo_257399.e at h
  rw [div_eq_iff (by positivity)] at h
  nlinarith [Complex.abs_arg_le_pi (-Complex.I / Complex.exp (Real.pi / 4 * Complex.I)), Real.pi_gt_three]
