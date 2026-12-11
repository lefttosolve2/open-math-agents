import OMAStatements.S_mse_2613531
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2613531.main := by
  intro K _ n A h
  rw [← one_add_one_eq_two] at h
  have key : (A + 1) * -(A + 1 + 1 + 1) = 1 := by
    have e : (A + 1) * -(A + 1 + 1 + 1) = 1 - (A + (1 + 1)) ^ 2 := by noncomm_ring
    rw [e, h, sub_zero]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse key)
