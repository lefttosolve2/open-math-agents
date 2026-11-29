import OMAStatements.S_mo_284826
import Mathlib

open OMA.S_mo_284826 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_284826.main := by
  intro a b c
  have m00 : scalarThreeBlock a b c 0 0 = 0 := rfl
  have m01 : scalarThreeBlock a b c 0 1 = star a := rfl
  have m02 : scalarThreeBlock a b c 0 2 = star b := rfl
  have m10 : scalarThreeBlock a b c 1 0 = a := rfl
  have m11 : scalarThreeBlock a b c 1 1 = 0 := rfl
  have m12 : scalarThreeBlock a b c 1 2 = star c := rfl
  have m20 : scalarThreeBlock a b c 2 0 = b := rfl
  have m21 : scalarThreeBlock a b c 2 1 = c := rfl
  have m22 : scalarThreeBlock a b c 2 2 = 0 := rfl
  unfold Matrix.charpoly
  rw [Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, m00, m01, m02, m10, m11, m12, m20, m21,
    m22]
  simp
  ring
