import OMAStatements.S_mse_4274179
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4274179.main := by
  intro n x y h
  have key : Matrix.vecMulVec x y * Matrix.vecMulVec x y = (dotProduct x y) • Matrix.vecMulVec x y := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  apply Matrix.inv_eq_right_inv
  set c := dotProduct x y with hcdef
  have hc : c - 1 ≠ 0 := sub_ne_zero.mpr h
  have ht : 1 / (c - 1) * c = 1 / (c - 1) + 1 := by
    first | (field_simp; ring) | field_simp
  rw [sub_mul, one_mul, mul_sub, mul_one, mul_smul_comm, key, smul_smul, ht, add_smul, one_smul]
  abel
