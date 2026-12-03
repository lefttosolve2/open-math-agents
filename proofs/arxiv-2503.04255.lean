import OMAStatements.S_arxiv_2503_04255
import Mathlib

/-!
Each entry of the left matrix is the integral over the plane of a product of a function of the
first variable and a function of the second variable, which is the product of the two
one-dimensional integrals: the corresponding entry of the Hadamard product.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_04255.main := by
  intro f g r u
  ext i j
  simp only [OMA.S_arxiv_2503_04255.starPair, OMA.S_arxiv_2503_04255.separable,
    Matrix.hadamard_apply]
  rw [← MeasureTheory.integral_prod_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  show f i z.1 * g i z.2 * (r j z.1 * u j z.2) = f i z.1 * r j z.1 * (g i z.2 * u j z.2)
  ring
