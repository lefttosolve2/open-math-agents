import OMAStatements.S_arxiv_2605_12911

open OMA.S_arxiv_2605_12911 UniversalEnvelopingAlgebra
open scoped TensorProduct

-- Khudoteplov–Sleptsov, (17). The two mixed products in the tensor algebra agree.
theorem OMA.solution : type_of% @OMA.S_arxiv_2605_12911.main := by
  intro L I _ _ _ X
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_pow]
  have h : primitiveCoproduct (ι ℂ (X i)) =
      ι ℂ (X i) ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] ι ℂ (X i) := by
    unfold primitiveCoproduct
    rw [lift_ι_apply]
    rfl
  rw [h]
  simp only [pow_two, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul, two_nsmul]
  abel
