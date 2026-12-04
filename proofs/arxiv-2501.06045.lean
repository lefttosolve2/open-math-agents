import OMAStatements.S_arxiv_2501_06045
import Mathlib

namespace OMA.D250106

open TensorProduct Coalgebra

variable {k H C : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    [AddCommGroup C] [Module k C] [Coalgebra k C]

lemma partL (π : H →ₗc[k] C) (A : Submodule k H)
    (hA : ∀ x ∈ A, comul (R := k) x ∈ LinearMap.range (A.subtype.rTensor H)) :
    (∀ x ∈ A, π.toLinearMap.rTensor H (comul x) = π 1 ⊗ₜ[k] x) ↔
      ∀ x ∈ A, π x = counit (R := k) x • π 1 := by
  constructor
  · intro h x hx
    have e1 : (counit (R := k) (A := H)).lTensor C (π.toLinearMap.rTensor H (comul x)) =
        π.toLinearMap.rTensor k ((counit (R := k) (A := H)).lTensor H (comul x)) := by
      rw [← LinearMap.comp_apply ((counit (R := k) (A := H)).lTensor C), LinearMap.lTensor_comp_rTensor,
        ← LinearMap.comp_apply (π.toLinearMap.rTensor k), LinearMap.rTensor_comp_lTensor]
    rw [Coalgebra.lTensor_counit_comul, LinearMap.rTensor_tmul, h x hx, LinearMap.lTensor_tmul] at e1
    have e2 := congrArg (TensorProduct.rid k C) e1
    rw [TensorProduct.rid_tmul, TensorProduct.rid_tmul, one_smul] at e2
    exact e2.symm
  · intro h x hx
    obtain ⟨y, hy⟩ := hA x hx
    have hcomp : π.toLinearMap ∘ₗ A.subtype =
        (LinearMap.toSpanSingleton k C (π 1)) ∘ₗ ((counit (R := k) (A := H)) ∘ₗ A.subtype) := by
      ext a
      simp [h a a.2]
    calc π.toLinearMap.rTensor H (comul x)
        = π.toLinearMap.rTensor H (A.subtype.rTensor H y) := by rw [hy]
      _ = (π.toLinearMap ∘ₗ A.subtype).rTensor H y := by rw [LinearMap.rTensor_comp_apply]
      _ = (LinearMap.toSpanSingleton k C (π 1)).rTensor H
            ((counit (R := k) (A := H)).rTensor H (A.subtype.rTensor H y)) := by
          rw [hcomp, LinearMap.rTensor_comp_apply, LinearMap.rTensor_comp_apply]
      _ = (LinearMap.toSpanSingleton k C (π 1)).rTensor H
            ((counit (R := k) (A := H)).rTensor H (comul x)) := by rw [hy]
      _ = π 1 ⊗ₜ[k] x := by
          rw [Coalgebra.rTensor_counit_comul, LinearMap.rTensor_tmul,
            LinearMap.toSpanSingleton_apply, one_smul]

lemma partR (π : H →ₗc[k] C) (B : Submodule k H)
    (hB : ∀ x ∈ B, comul (R := k) x ∈ LinearMap.range (B.subtype.lTensor H)) :
    (∀ x ∈ B, π.toLinearMap.lTensor H (comul x) = x ⊗ₜ[k] π 1) ↔
      ∀ x ∈ B, π x = counit (R := k) x • π 1 := by
  constructor
  · intro h x hx
    have e1 : (counit (R := k) (A := H)).rTensor C (π.toLinearMap.lTensor H (comul x)) =
        π.toLinearMap.lTensor k ((counit (R := k) (A := H)).rTensor H (comul x)) := by
      rw [← LinearMap.comp_apply ((counit (R := k) (A := H)).rTensor C), LinearMap.rTensor_comp_lTensor,
        ← LinearMap.comp_apply (π.toLinearMap.lTensor k), LinearMap.lTensor_comp_rTensor]
    rw [Coalgebra.rTensor_counit_comul, LinearMap.lTensor_tmul, h x hx, LinearMap.rTensor_tmul] at e1
    have e2 := congrArg (TensorProduct.lid k C) e1
    rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul, one_smul] at e2
    exact e2.symm
  · intro h x hx
    obtain ⟨y, hy⟩ := hB x hx
    have hcomp : π.toLinearMap ∘ₗ B.subtype =
        (LinearMap.toSpanSingleton k C (π 1)) ∘ₗ ((counit (R := k) (A := H)) ∘ₗ B.subtype) := by
      ext a
      simp [h a a.2]
    calc π.toLinearMap.lTensor H (comul x)
        = π.toLinearMap.lTensor H (B.subtype.lTensor H y) := by rw [hy]
      _ = (π.toLinearMap ∘ₗ B.subtype).lTensor H y := by rw [LinearMap.lTensor_comp_apply]
      _ = (LinearMap.toSpanSingleton k C (π 1)).lTensor H
            ((counit (R := k) (A := H)).lTensor H (B.subtype.lTensor H y)) := by
          rw [hcomp, LinearMap.lTensor_comp_apply, LinearMap.lTensor_comp_apply]
      _ = (LinearMap.toSpanSingleton k C (π 1)).lTensor H
            ((counit (R := k) (A := H)).lTensor H (comul x)) := by rw [hy]
      _ = x ⊗ₜ[k] π 1 := by
          rw [Coalgebra.lTensor_counit_comul, LinearMap.lTensor_tmul,
            LinearMap.toSpanSingleton_apply, one_smul]

lemma partK (π : H →ₗc[k] C) (A : Submodule k H) (h1 : (1 : H) ∈ A) :
    (∀ x ∈ A, π x = counit (R := k) x • π 1) ↔
      A ⊓ LinearMap.ker (counit (R := k) (A := H)) ≤ LinearMap.ker π.toLinearMap := by
  constructor
  · intro h x hx
    obtain ⟨hxA, hxk⟩ := Submodule.mem_inf.mp hx
    rw [LinearMap.mem_ker] at hxk ⊢
    rw [show π.toLinearMap x = π x from rfl, h x hxA, hxk, zero_smul]
  · intro h x hx
    have hmem : x - counit (R := k) x • (1 : H) ∈ A ⊓ LinearMap.ker (counit (R := k) (A := H)) := by
      refine Submodule.mem_inf.mpr ⟨A.sub_mem hx (A.smul_mem _ h1), ?_⟩
      rw [LinearMap.mem_ker, map_sub, map_smul, Bialgebra.counit_one, smul_eq_mul, mul_one, sub_self]
    have := h hmem
    rw [LinearMap.mem_ker, map_sub, map_smul] at this
    rw [← sub_eq_zero]
    exact this

theorem key_main : type_of% @OMA.S_arxiv_2501_06045.main := by
  intro k H C _ _ _ _ _ _ _ π _ A B hA hB L R
  refine ⟨partL π A hA, partR π B hB, fun h1 => (partL π A hA).trans (partK π A h1),
    fun h1 => (partR π B hB).trans (partK π B h1)⟩

end OMA.D250106

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_06045.main := OMA.D250106.key_main
