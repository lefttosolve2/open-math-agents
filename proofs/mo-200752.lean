import OMAStatements.S_mo_200752

namespace OMA.P_mo_200752

open OMA.S_mo_200752 TensorProduct
open scoped TensorProduct BigOperators

theorem solution : type_of% @OMA.S_mo_200752.main := by
  intro K X Y U _ _ _ _ _ _ _ _ f ι _ b x
  -- Express coevaluation K U 1 in terms of the arbitrary basis b
  have hcoev : coevaluation K U 1 = ∑ i : ι, b i ⊗ₜ[K] b.coord i := by
    rw [coevaluation_apply_one]
    dsimp only
    let bU := Module.Basis.ofVectorSpace K U
    have h1 : (∑ j : Module.Basis.ofVectorSpaceIndex K U, bU j ⊗ₜ[K] bU.coord j) =
        ∑ j : Module.Basis.ofVectorSpaceIndex K U,
          ∑ i : ι, b i ⊗ₜ[K] ((b.coord i (bU j)) • bU.coord j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_lhs => rw [← b.sum_repr (bU j)]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.smul_tmul]
      rfl
    change (∑ j : Module.Basis.ofVectorSpaceIndex K U, bU j ⊗ₜ[K] bU.coord j) = _
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← TensorProduct.tmul_sum]
    congr 1
    ext u
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    have hu := bU.sum_repr u
    conv_rhs => rw [← hu]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  -- Helper: contracting (z ⊗ₜ φ) on the right equals applying (id ⊗ φ) to z
  have hstep : ∀ (z : Y ⊗[K] U) (φ : Module.Dual K U),
      (TensorProduct.rid K Y)
        (TensorProduct.map LinearMap.id (contractRight K U)
          (TensorProduct.assoc K Y U (Module.Dual K U) (z ⊗ₜ[K] φ))) =
      (TensorProduct.rid K Y)
        (TensorProduct.map LinearMap.id φ z) := by
    intro z φ
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul y u => simp
    | add z₁ z₂ hz₁ hz₂ =>
      simp only [TensorProduct.add_tmul, map_add, hz₁, hz₂]
  rw [hcoev, TensorProduct.tmul_sum, map_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (TensorProduct.rid K Y)
      (TensorProduct.map LinearMap.id (contractRight K U)
        (TensorProduct.assoc K Y U (Module.Dual K U)
          (f (x ⊗ₜ[K] b i) ⊗ₜ[K] b.coord i))) = _
  exact hstep (f (x ⊗ₜ[K] b i)) (b.coord i)

end OMA.P_mo_200752

theorem OMA.solution : type_of% @OMA.S_mo_200752.main :=
  OMA.P_mo_200752.solution
