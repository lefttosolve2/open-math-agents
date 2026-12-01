import OMAStatements.S_mo_284826
import Mathlib

open OMA.S_mo_284826

theorem OMA.solution : type_of% @OMA.S_mo_284826.main := by
  intro a b c
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.charmatrix_apply, Matrix.diagonal, scalarThreeBlock, map_add, map_mul] <;> ring
