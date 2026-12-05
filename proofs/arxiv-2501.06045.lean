import OMAStatements.S_arxiv_2501_06045
import Mathlib

open TensorProduct Coalgebra

namespace OMA.S_arxiv_2501_06045.Aux

variable {k H C : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    [AddCommGroup C] [Module k C]

/-- Right coideal: left coinvariance is the same as `π x = ε x • π 1` on `A`. -/
lemma left_iff (π : H →ₗ[k] C) (A : Submodule k H)
    (hA : ∀ x ∈ A, comul (R := k) x ∈ LinearMap.range (A.subtype.rTensor H)) :
    (∀ x ∈ A, π.rTensor H (comul x) = π 1 ⊗ₜ[k] x) ↔
      ∀ x ∈ A, π x = counit (R := k) x • π 1 := by
  constructor
  · intro h x hx
    have key : ∀ t : H ⊗[k] H,
        TensorProduct.rid k C ((counit (R := k)).lTensor C (π.rTensor H t)) =
          π (TensorProduct.rid k H ((counit (R := k)).lTensor H t)) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp
      | add a b ha hb => simp only [map_add, ha, hb]
    have h1 := key (comul x)
    rw [h x hx, Coalgebra.lTensor_counit_comul] at h1
    simpa using h1.symm
  · intro h x hx
    obtain ⟨t, ht⟩ := hA x hx
    have key : ∀ t : A ⊗[k] H, π.rTensor H (A.subtype.rTensor H t) =
        π 1 ⊗ₜ[k] (TensorProduct.lid k H
          ((counit (R := k)).rTensor H (A.subtype.rTensor H t))) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        simp only [LinearMap.rTensor_tmul, Submodule.subtype_apply, TensorProduct.lid_tmul]
        rw [h a a.2, TensorProduct.smul_tmul]
      | add a b ha hb => simp only [map_add, ha, hb, TensorProduct.tmul_add]
    have h1 := key t
    rw [ht, Coalgebra.rTensor_counit_comul] at h1
    simpa using h1

/-- Left coideal: right coinvariance is the same as `π x = ε x • π 1` on `B`. -/
lemma right_iff (π : H →ₗ[k] C) (B : Submodule k H)
    (hB : ∀ x ∈ B, comul (R := k) x ∈ LinearMap.range (B.subtype.lTensor H)) :
    (∀ x ∈ B, π.lTensor H (comul x) = x ⊗ₜ[k] π 1) ↔
      ∀ x ∈ B, π x = counit (R := k) x • π 1 := by
  constructor
  · intro h x hx
    have key : ∀ t : H ⊗[k] H,
        TensorProduct.lid k C ((counit (R := k)).rTensor C (π.lTensor H t)) =
          π (TensorProduct.lid k H ((counit (R := k)).rTensor H t)) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp
      | add a b ha hb => simp only [map_add, ha, hb]
    have h1 := key (comul x)
    rw [h x hx, Coalgebra.rTensor_counit_comul] at h1
    simpa using h1.symm
  · intro h x hx
    obtain ⟨t, ht⟩ := hB x hx
    have key : ∀ t : H ⊗[k] B, π.lTensor H (B.subtype.lTensor H t) =
        (TensorProduct.rid k H
          ((counit (R := k)).lTensor H (B.subtype.lTensor H t))) ⊗ₜ[k] π 1 := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        simp only [LinearMap.lTensor_tmul, Submodule.subtype_apply, TensorProduct.rid_tmul]
        rw [h b b.2, TensorProduct.smul_tmul]
      | add a b ha hb => simp only [map_add, ha, hb, TensorProduct.add_tmul]
    have h1 := key t
    rw [ht, Coalgebra.lTensor_counit_comul] at h1
    simpa using h1

/-- For a subspace containing the unit, the pointwise criterion is the containment
of the augmentation subspace in the kernel. -/
lemma aug_iff (π : H →ₗ[k] C) (A : Submodule k H) (h1 : (1 : H) ∈ A) :
    (∀ x ∈ A, π x = counit (R := k) x • π 1) ↔
      A ⊓ LinearMap.ker (counit (R := k)) ≤ LinearMap.ker π := by
  constructor
  · intro h x hx
    rw [Submodule.mem_inf, LinearMap.mem_ker] at hx
    rw [LinearMap.mem_ker, h x hx.1, hx.2, zero_smul]
  · intro h x hx
    have hx' : x - counit (R := k) x • (1 : H) ∈ A ⊓ LinearMap.ker (counit (R := k)) := by
      refine ⟨A.sub_mem hx (A.smul_mem _ h1), ?_⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, Bialgebra.counit_one,
        smul_eq_mul, mul_one, sub_self]
    have h2 := h hx'
    rw [LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero] at h2
    exact h2

end OMA.S_arxiv_2501_06045.Aux

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_06045.main := by
  intro k H C _ _ _ _ _ _ _ π _ A B hA hB
  intro L R
  have hL := OMA.S_arxiv_2501_06045.Aux.left_iff π.toLinearMap A hA
  have hR := OMA.S_arxiv_2501_06045.Aux.right_iff π.toLinearMap B hB
  refine ⟨hL, hR, fun h1 => hL.trans ?_, fun h1 => hR.trans ?_⟩
  · exact OMA.S_arxiv_2501_06045.Aux.aug_iff π.toLinearMap A h1
  · exact OMA.S_arxiv_2501_06045.Aux.aug_iff π.toLinearMap B h1
