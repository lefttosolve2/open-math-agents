import OMAStatements.S_mo_310173
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_310173.main := by
  intro n k A B U V hA hC
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hCC : (1 + V * B * A⁻¹ * U) * (1 + V * B * A⁻¹ * U)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hC)
  generalize (1 + V * B * A⁻¹ * U)⁻¹ = D at hCC ⊢
  apply Matrix.inv_eq_right_inv
  have key : U * D * V * B * A⁻¹ + U * V * B * A⁻¹ * U * D * V * B * A⁻¹ = U * V * B * A⁻¹ := by
    have h := congrArg (fun M => U * M * V * B * A⁻¹) hCC
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      ← Matrix.mul_assoc] at h
    exact h
  simp only [Matrix.add_mul, Matrix.mul_sub, ← Matrix.mul_assoc, hAA, Matrix.one_mul]
  generalize U * V * B * A⁻¹ * U * D * V * B * A⁻¹ = Z at key ⊢
  generalize U * D * V * B * A⁻¹ = X at key ⊢
  generalize U * V * B * A⁻¹ = Y at key ⊢
  rw [← key]
  abel
