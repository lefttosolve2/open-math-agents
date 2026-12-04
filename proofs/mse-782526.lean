import OMAStatements.S_mse_782526
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_782526.main := by
  intro n A B hA hB hAB
  have hA' := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hB' := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have e : A⁻¹ + B⁻¹ = A⁻¹ * (A + B) * B⁻¹ := by
    rw [mul_add, add_mul, Matrix.nonsing_inv_mul A hA', one_mul, mul_assoc, Matrix.mul_nonsing_inv B hB', mul_one, add_comm]
  rw [e]
  have hAi : IsUnit A⁻¹ := (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_nonsing_inv_det A hA')
  have hBi : IsUnit B⁻¹ := (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_nonsing_inv_det B hB')
  exact (hAi.mul hAB).mul hBi
