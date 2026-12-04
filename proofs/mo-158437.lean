import OMAStatements.S_mo_158437
import Mathlib
namespace OMA.X_mo_158437

theorem aux : True := trivial

end OMA.X_mo_158437

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_158437.main := by
  intro K U V W _ _ _ _ _ _ A B C D E F G H I hA hS
  let _ : Invertible A := Matrix.invertibleOfIsUnitDet A hA
  have hS' : IsUnit (I - G * ⅟A * C).det := by rwa [invOf_eq_nonsing_inv]
  let _ : Invertible (I - G * ⅟A * C) := Matrix.invertibleOfIsUnitDet _ hS'
  let _ : Invertible (fromBlocks A C G I) := fromBlocks₁₁Invertible A C G I
  refine ⟨isUnit_det_of_invertible _, ?_⟩
  rw [← invOf_eq_nonsing_inv (fromBlocks A C G I), invOf_fromBlocks₁₁_eq,
    fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp only [invOf_eq_nonsing_inv]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_assoc]
  abel
