import OMAStatements.S_mo_259798

namespace OMA.P_mo_259798

open OMA.S_mo_259798
open scoped ComplexOrder Matrix BigOperators

private def topLeft : A →ₗ[ℂ] ℂ where
  toFun M := M 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma topLeft_apply (M : A) : topLeft M = M 0 0 := rfl

theorem solution : type_of% @OMA.S_mo_259798.main := by
  refine ⟨topLeft, ?_, ?_, ?_, ?_⟩
  · simp [topLeft_apply]
  · intro n X
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.map_apply, topLeft_apply,
        Matrix.mul_apply, Matrix.star_apply, Matrix.sum_apply, star_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Fin.sum_univ_two, star_mul, star_star]
    · intro x
      have heq : star x ⬝ᵥ ((star X * X).map topLeft).mulVec x =
          ∑ k : Fin n, ∑ a : Fin 2,
            star (∑ j : Fin n, X k j a 0 * x j) * (∑ j : Fin n, X k j a 0 * x j) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, topLeft_apply,
          Matrix.mul_apply, Matrix.star_apply, Matrix.sum_apply, Pi.star_apply, star_sum,
          star_mul, Finset.mul_sum, Finset.sum_mul]
        conv_lhs =>
          arg 2; ext i
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        conv_lhs =>
          arg 2; ext i
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [heq]
      refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun a _ => ?_
      have h := mul_star_self_nonneg (star (∑ j : Fin n, X k j a 0 * x j))
      simpa [star_star] using h
  · let p : Projection :=
      ⟨!![(1 / 2 : ℂ), (1 / 2 : ℂ); (1 / 2 : ℂ), (1 / 2 : ℂ)], by
        constructor
        · ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.star_apply]
        · ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num⟩
    refine ⟨p, ?_⟩
    simp only [topLeft_apply, p, Matrix.of_apply, Matrix.cons_val_zero]
    norm_num
  · rintro ⟨rankImage, hcompat⟩
    let p₁ : Projection :=
      ⟨!![(0 : ℂ), 0; 0, 1], by
        constructor
        · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
        · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
    let q₁ : Projection :=
      ⟨!![(1 : ℂ), 0; 0, 0], by
        constructor
        · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
        · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
    let v : A := !![(0 : ℂ), 1; 0, 0]
    have heq : rankImage p₁ = rankImage q₁ := by
      refine hcompat.1 p₁ q₁ ⟨v, ?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [v, p₁, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [v, q₁, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
    have hp0 : rankImage p₁ = 0 := hcompat.2.1 p₁ rfl
    have hq1 : rankImage q₁ = 1 := hcompat.2.2 q₁ rfl
    omega

end OMA.P_mo_259798

theorem OMA.solution : type_of% @OMA.S_mo_259798.main :=
  OMA.P_mo_259798.solution
