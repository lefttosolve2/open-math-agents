import OMAStatements.S_arxiv_2605_12911
import Mathlib

/-!
The coproduct is the algebra map lifted from the primitive Lie map, so each generator
`a = ι x` is sent to `a ⊗ 1 + 1 ⊗ a`. The image of a sum of squares is the sum of the
squares of these images, and each square expands into the three stated terms.
-/

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_arxiv_2605_12911.main := by
  intro L I _ _ _ X
  have key : ∀ x : L, OMA.S_arxiv_2605_12911.primitiveCoproduct
      (UniversalEnvelopingAlgebra.ι ℂ x) =
      UniversalEnvelopingAlgebra.ι ℂ x ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] UniversalEnvelopingAlgebra.ι ℂ x := by
    intro x
    unfold OMA.S_arxiv_2605_12911.primitiveCoproduct
    exact UniversalEnvelopingAlgebra.lift_ι_apply ℂ _ x
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, key]
  simp only [sq, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    two_smul]
  abel
