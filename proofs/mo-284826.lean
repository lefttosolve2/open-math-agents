import OMAStatements.S_mo_284826
import Mathlib

-- Problem: characteristic polynomial of a 3 x 3 hermitian block pattern (MathOverflow 284826)
-- Expand det (X I - M) with Matrix.det_fin_three and simplify the entries of the charmatrix.

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_284826.main := by
  intro a b c
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.charmatrix_apply, OMA.S_mo_284826.scalarThreeBlock, Matrix.diagonal]
  ring
