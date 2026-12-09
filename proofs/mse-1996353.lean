import OMAStatements.S_mse_1996353
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1996353.main := by
  intro K _ n A B hB hAB
  by_contra h
  have hd : IsUnit A.det := isUnit_iff_ne_zero.mpr h
  apply hB
  calc B = A⁻¹ * (A * B) := by rw [← mul_assoc, Matrix.nonsing_inv_mul A hd, one_mul]
    _ = 0 := by rw [hAB, mul_zero]
