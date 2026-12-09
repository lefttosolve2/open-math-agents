import OMAStatements.S_mse_29362
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_29362.main := by
  intro K _ n A h
  have h2 : A * A = (4 : K) • A + (4 : K) • (1 : Matrix (Fin n) (Fin n) K) := by
    rw [← sq, ← h]
    abel
  have e : (A + 1) * ((5 : K) • (1 : Matrix (Fin n) (Fin n) K) - A) = 1 := by
    rw [add_mul, one_mul, mul_sub, Matrix.mul_smul, mul_one, h2]
    module
  have hd : (A + 1).det * ((5 : K) • (1 : Matrix (Fin n) (Fin n) K) - A).det = 1 := by
    rw [← Matrix.det_mul, e, Matrix.det_one]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.of_mul_eq_one _ hd)
