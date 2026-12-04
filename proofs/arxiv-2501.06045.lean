import OMAStatements.S_arxiv_2501_06045
import Mathlib

namespace OMA.X_arxiv_2501_06045

open TensorProduct Coalgebra

variable {k H C : Type*} [Field k] [Ring H] [HopfAlgebra k H] [AddCommGroup C] [Module k C]

lemma right_condition (f : H →ₗ[k] C) (A : Submodule k H)
    (hA : ∀ x ∈ A, comul (R := k) x ∈ LinearMap.range (A.subtype.rTensor H)) :
    (∀ x ∈ A, f.rTensor H (comul x) = f 1 ⊗ₜ[k] x) ↔
      ∀ x ∈ A, f x = counit (R := k) x • f 1 := by
  constructor
  · intro h x hx
    have h' := congrArg (fun t => TensorProduct.rid k C ((counit (R := k) (A := H)).lTensor C t))
      (h x hx)
    have he : (counit (R := k) (A := H)).lTensor C ∘ₗ f.rTensor H =
        f.rTensor k ∘ₗ (counit (R := k) (A := H)).lTensor H := by
      rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
    change TensorProduct.rid k C
      (((counit (R := k) (A := H)).lTensor C ∘ₗ f.rTensor H) (comul x)) = _ at h'
    rw [he, LinearMap.comp_apply, lTensor_counit_comul] at h'
    simpa using h'
  · intro h x hx
    obtain ⟨t, ht⟩ := hA x hx
    have he (u : A ⊗[k] H) :
        f.rTensor H (A.subtype.rTensor H u) =
          f 1 ⊗ₜ[k] TensorProduct.lid k H
            ((counit (R := k) (A := H)).rTensor H (A.subtype.rTensor H u)) := by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        simp only [LinearMap.rTensor_tmul, Submodule.subtype_apply, TensorProduct.lid_tmul]
        rw [h a a.property, smul_tmul, tmul_smul]
      | add u v hu hv => simp only [map_add, hu, hv, tmul_add]
    have h' := he t
    rw [ht, rTensor_counit_comul] at h'
    simpa using h'

lemma left_condition (f : H →ₗ[k] C) (A : Submodule k H)
    (hA : ∀ x ∈ A, comul (R := k) x ∈ LinearMap.range (A.subtype.lTensor H)) :
    (∀ x ∈ A, f.lTensor H (comul x) = x ⊗ₜ[k] f 1) ↔
      ∀ x ∈ A, f x = counit (R := k) x • f 1 := by
  constructor
  · intro h x hx
    have h' := congrArg (fun t => TensorProduct.lid k C ((counit (R := k) (A := H)).rTensor C t))
      (h x hx)
    have he : (counit (R := k) (A := H)).rTensor C ∘ₗ f.lTensor H =
        f.lTensor k ∘ₗ (counit (R := k) (A := H)).rTensor H := by
      rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
    change TensorProduct.lid k C
      (((counit (R := k) (A := H)).rTensor C ∘ₗ f.lTensor H) (comul x)) = _ at h'
    rw [he, LinearMap.comp_apply, rTensor_counit_comul] at h'
    simpa using h'
  · intro h x hx
    obtain ⟨t, ht⟩ := hA x hx
    have he (u : H ⊗[k] A) :
        f.lTensor H (A.subtype.lTensor H u) =
          TensorProduct.rid k H
            ((counit (R := k) (A := H)).lTensor H (A.subtype.lTensor H u)) ⊗ₜ[k] f 1 := by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        simp only [LinearMap.lTensor_tmul, Submodule.subtype_apply, TensorProduct.rid_tmul]
        rw [h b b.property, smul_tmul, tmul_smul]
      | add u v hu hv => simp only [map_add, hu, hv, add_tmul]
    have h' := he t
    rw [ht, lTensor_counit_comul] at h'
    simpa using h'

lemma augmentation (f : H →ₗ[k] C) (A : Submodule k H) (h1 : (1 : H) ∈ A) :
    (∀ x ∈ A, f x = counit (R := k) x • f 1) ↔
      A ⊓ LinearMap.ker (counit (R := k)) ≤ LinearMap.ker f := by
  constructor
  · intro h x hx
    rw [LinearMap.mem_ker, h x hx.1, LinearMap.mem_ker.mp hx.2, zero_smul]
  · intro h x hx
    have hm : x - counit (R := k) x • (1 : H) ∈ A ⊓ LinearMap.ker (counit (R := k)) := by
      refine ⟨A.sub_mem hx (A.smul_mem _ h1), ?_⟩
      simp [LinearMap.mem_ker, map_sub, map_smul, Bialgebra.counit_one]
    have hz := LinearMap.mem_ker.mp (h hm)
    simpa [map_sub, map_smul, sub_eq_zero] using hz

end OMA.X_arxiv_2501_06045

open OMA.X_arxiv_2501_06045

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_06045.main := by
  intro k H C _ _ _ _ _ _ _ π _ A B hA hB
  exact ⟨right_condition π.toLinearMap A hA, left_condition π.toLinearMap B hB,
    fun h1 => (right_condition π.toLinearMap A hA).trans (augmentation π.toLinearMap A h1),
    fun h1 => (left_condition π.toLinearMap B hB).trans (augmentation π.toLinearMap B h1)⟩
