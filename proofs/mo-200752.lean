import OMAStatements.S_mo_200752
import Mathlib

namespace OMA.X_mo_200752
open TensorProduct

lemma coev_eq {K U ι : Type} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [Fintype ι] (b : Module.Basis ι K U) :
    coevaluation K U 1 = ∑ i, b i ⊗ₜ[K] b.coord i := by
  rw [coevaluation_apply_one]
  have h : ∀ j, (Module.Basis.ofVectorSpace K U) j ⊗ₜ[K] (Module.Basis.ofVectorSpace K U).coord j =
      ∑ i, b i ⊗ₜ[K] (b.repr ((Module.Basis.ofVectorSpace K U) j) i •
        (Module.Basis.ofVectorSpace K U).coord j) := by
    intro j
    conv_lhs => rw [← b.sum_repr ((Module.Basis.ofVectorSpace K U) j)]
    rw [TensorProduct.sum_tmul]
    apply Finset.sum_congr rfl
    intro i _
    rw [TensorProduct.smul_tmul]
  simp only [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← TensorProduct.tmul_sum]
  congr 1
  simpa [Module.Basis.coord_apply] using
    (Module.Basis.ofVectorSpace K U).sum_dual_apply_smul_coord (b.coord i)

lemma contr {K Y U : Type} [Field K] [AddCommGroup Y] [Module K Y] [AddCommGroup U] [Module K U]
    (φ : Module.Dual K U) (t : Y ⊗[K] U) :
    (TensorProduct.rid K Y) (TensorProduct.map LinearMap.id (contractRight K U)
      (TensorProduct.assoc K Y U (Module.Dual K U) (t ⊗ₜ[K] φ))) =
    (TensorProduct.rid K Y) (TensorProduct.map LinearMap.id φ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul y u => simp [contractRight_apply]
  | add s t hs ht => rw [TensorProduct.add_tmul, map_add, map_add, map_add, hs, ht, map_add, map_add]

end OMA.X_mo_200752

open TensorProduct OMA.X_mo_200752 in
theorem OMA.solution : type_of% @OMA.S_mo_200752.main := by
  intro K X Y U _ _ _ _ _ _ _ _ f ι _ b x
  rw [coev_eq b, TensorProduct.tmul_sum]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.id_apply, contr]
