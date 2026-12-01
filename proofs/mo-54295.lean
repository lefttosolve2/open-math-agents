import OMAStatements.S_mo_54295
import Mathlib

open scoped Kronecker Matrix

theorem OMA.solution : type_of% @OMA.S_mo_54295.main := by
  intro n X Y
  ext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.kroneckerMap_apply,
    Matrix.vec, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, add_mul,
    Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
