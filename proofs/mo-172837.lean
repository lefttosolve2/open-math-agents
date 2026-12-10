import OMAStatements.S_mo_172837
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_172837.main := by
  intro a b d₁ d₂ d₃
  rw [Matrix.det_fin_two]
  simp [Matrix.submatrix, OMA.S_mo_172837.perturbedPath] <;> ring
