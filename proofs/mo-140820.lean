import OMAStatements.S_mo_140820
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_140820.main := by
  intro n A U hA hB
  let B := 1 + U.transpose * A⁻¹ * U
  have ha : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hb : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB)
  have h : (A + U * U.transpose) * (A⁻¹ * U) = U * B := by
    dsimp [B]
    rw [Matrix.add_mul, ← Matrix.mul_assoc A, ha, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  apply Matrix.inv_eq_right_inv
  change (A + U * U.transpose) * (A⁻¹ - A⁻¹ * U * B⁻¹ * U.transpose * A⁻¹) = 1
  rw [Matrix.mul_sub, ← Matrix.mul_assoc (A + _), ← Matrix.mul_assoc (A + _), ← Matrix.mul_assoc (A + _), h, Matrix.mul_assoc U B, hb, Matrix.mul_one, Matrix.add_mul, ha]
  abel
