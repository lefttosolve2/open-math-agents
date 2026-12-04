import OMAStatements.S_arxiv_2605_12911

open scoped TensorProduct
open OMA.S_arxiv_2605_12911 UniversalEnvelopingAlgebra

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_12911.main := by
  intro L I _ _ _ X
  have coproduct_generator (x : L) :
      primitiveCoproduct (ι ℂ x) = ι ℂ x ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] ι ℂ x := by
    unfold primitiveCoproduct
    rw [lift_ι_apply]
    rfl
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_pow, coproduct_generator]
  simp only [pow_two, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul, two_nsmul]
  let x := ι ℂ (X i)
  let leftSquare := (x * x) ⊗ₜ[ℂ] (1 : UniversalEnvelopingAlgebra ℂ L)
  let rightSquare := (1 : UniversalEnvelopingAlgebra ℂ L) ⊗ₜ[ℂ] (x * x)
  let mixed := x ⊗ₜ[ℂ] x
  change (leftSquare + mixed) + (mixed + rightSquare) =
    (leftSquare + rightSquare) + (mixed + mixed)
  ac_rfl
