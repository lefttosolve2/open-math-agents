import OMAStatements.S_mo_158437
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_158437.main := by
  intro K U V W _ _ _ _ _ _ A B C D E F G H I hA hS0
  letI iA : Invertible A := Matrix.invertibleOfIsUnitDet A hA
  have hAinv : A⁻¹ = ⅟A := (Matrix.invOf_eq_nonsing_inv A).symm
  rw [hAinv] at hS0 ⊢
  letI iS : Invertible (I - G * ⅟A * C) := Matrix.invertibleOfIsUnitDet _ hS0
  have hSinv : (I - G * ⅟A * C)⁻¹ = ⅟(I - G * ⅟A * C) :=
    (Matrix.invOf_eq_nonsing_inv _).symm
  letI iM : Invertible (Matrix.fromBlocks A C G I) := Matrix.fromBlocks₁₁Invertible A C G I
  have hMinv : (Matrix.fromBlocks A C G I)⁻¹ = ⅟(Matrix.fromBlocks A C G I) :=
    (Matrix.invOf_eq_nonsing_inv _).symm
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_fromBlocks₁₁]
    exact hA.mul hS0
  · rw [hSinv, hMinv, Matrix.invOf_fromBlocks₁₁_eq, Matrix.fromCols_mul_fromBlocks,
      Matrix.fromCols_mul_fromRows]
    generalize ⅟(I - G * ⅟A * C) = T
    generalize ⅟A = a
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_assoc]
    abel
