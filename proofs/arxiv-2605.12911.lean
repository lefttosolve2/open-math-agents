import OMAStatements.S_arxiv_2605_12911
import Mathlib

open UniversalEnvelopingAlgebra
open scoped TensorProduct

theorem OMA.primitiveCoproduct_ι {L : Type*} [LieRing L] [LieAlgebra ℂ L] (x : L) :
    OMA.S_arxiv_2605_12911.primitiveCoproduct (ι ℂ x) =
      ι ℂ x ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] ι ℂ x := by
  unfold OMA.S_arxiv_2605_12911.primitiveCoproduct
  exact UniversalEnvelopingAlgebra.lift_ι_apply ℂ _ x

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_12911.main := by
  intro L I _ _ _ X
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_pow, OMA.primitiveCoproduct_ι]
  simp only [pow_two, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  abel
