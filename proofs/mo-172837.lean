import OMAStatements.S_mo_172837
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_172837.main := by
  intro a b d₁ d₂ d₃
  simp [OMA.S_mo_172837.perturbedPath, Matrix.det_fin_two, Matrix.submatrix]
  ring
