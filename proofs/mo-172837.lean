import OMAStatements.S_mo_172837
import Mathlib

/-!
# MO 172837: a principal 2×2 minor of the perturbed path Laplacian

The minor on rows and columns `{1, 2}` is `(a+b+d₂)(b+d₃) - b²`, which expands to the stated
polynomial.
-/

namespace OMA.P172837

open OMA.S_mo_172837

theorem main' : ∀ a b d₁ d₂ d₃ : ℚ,
    Matrix.det ((perturbedPath a b d₁ d₂ d₃).submatrix ![1, 2] ![1, 2]) =
      a*b + a*d₃ + b*d₂ + b*d₃ + d₂*d₃ := by
  intro a b d₁ d₂ d₃
  simp [Matrix.det_fin_two, perturbedPath, Matrix.submatrix]
  ring

end OMA.P172837

theorem OMA.solution : type_of% @OMA.S_mo_172837.main := OMA.P172837.main'
