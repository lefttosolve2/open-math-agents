import OMAStatements.S_arxiv_2605_12911
import Mathlib

open OMA.S_arxiv_2605_12911 UniversalEnvelopingAlgebra TensorProduct in
theorem OMA.solution : type_of% @OMA.S_arxiv_2605_12911.main := by
  intro L I _ _ _ X
  have hι : ∀ x : L, primitiveCoproduct (ι ℂ x) = ι ℂ x ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] ι ℂ x := by
    intro x
    unfold primitiveCoproduct
    rw [lift_ι_apply]
    rfl
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, hι, pow_two, pow_two, add_mul, mul_add, mul_add,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  simp only [mul_one, one_mul, two_smul]
  abel
