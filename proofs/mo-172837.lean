import OMAStatements.S_mo_172837
import Mathlib

/-!
# Proof of MO 172837: Cofactor of a perturbed three-vertex path Laplacian

Expanding the `2 × 2` determinant via `Matrix.det_fin_two` reduces the `(0, 0)` cofactor directly
to `a * b + a * d₃ + b * d₂ + b * d₃ + d₂ * d₃`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_172837.main := by
  intro a b d₁ d₂ d₃
  rw [Matrix.det_fin_two]
  dsimp [OMA.S_mo_172837.perturbedPath, Matrix.submatrix]
  simp
  ring
