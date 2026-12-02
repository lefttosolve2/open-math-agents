import OMAStatements.S_mo_158437
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.Abel

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_158437.main := by
  intro K U V W _ _ _ _ _ _ A B C D E F G H I hA hS
  classical
  letI := Matrix.invertibleOfIsUnitDet A hA
  have hM : IsUnit (fromBlocks A C G I).det := by
    rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
    exact hA.mul hS
  refine ⟨hM, ?_⟩
  letI := Matrix.invertibleOfIsUnitDet (I - G * A⁻¹ * C) hS
  letI := Matrix.invertibleOfIsUnitDet (fromBlocks A C G I) hM
  have hinv := Matrix.invOf_fromBlocks₁₁_eq A C G I
  simp only [Matrix.invOf_eq_nonsing_inv] at hinv
  rw [hinv, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  abel
