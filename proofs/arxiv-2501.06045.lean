import OMAStatements.S_arxiv_2501_06045

open Coalgebra

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_06045.main := by
  intro k H C _ _ _ _ _ _ _ π _ A B hA hB
  dsimp only
  have hL : (∀ x ∈ A, π.toLinearMap.rTensor H (comul x) = TensorProduct.tmul k (π 1) x) ↔
      (∀ x ∈ A, π x = counit (R := k) x • π 1) := by
    constructor
    · intro h x hx
      have hx' := h x hx
      have h1 := congrArg ((TensorProduct.rid k C).toLinearMap ∘ₗ (counit (R := k) (A := H)).lTensor C) hx'
      have hlhs : ((TensorProduct.rid k C).toLinearMap ∘ₗ (counit (R := k) (A := H)).lTensor C)
          (π.toLinearMap.rTensor H (comul x)) = π x := by
        change TensorProduct.rid k C ((counit (R := k) (A := H)).lTensor C
          (π.toLinearMap.rTensor H (comul x))) = π x
        have hswap : ((counit (R := k) (A := H)).lTensor C ∘ₗ π.toLinearMap.rTensor H) (comul x) =
            (π.toLinearMap.rTensor k ∘ₗ (counit (R := k) (A := H)).lTensor H) (comul x) := by
          rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
        change TensorProduct.rid k C (((counit (R := k) (A := H)).lTensor C ∘ₗ
          π.toLinearMap.rTensor H) (comul x)) = π x
        rw [hswap]
        simp only [LinearMap.comp_apply, Coalgebra.lTensor_counit_comul,
          LinearMap.rTensor_tmul, TensorProduct.rid_tmul, one_smul]
        rfl
      have hrhs : ((TensorProduct.rid k C).toLinearMap ∘ₗ (counit (R := k) (A := H)).lTensor C)
          (TensorProduct.tmul k (π 1) x) = counit (R := k) x • π 1 := by
        simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul]
      rw [hlhs, hrhs] at h1
      exact h1
    · intro h x hx
      obtain ⟨t, ht⟩ := hA x hx
      rw [← ht]
      have hcomp : π.toLinearMap ∘ₗ A.subtype =
          (LinearMap.toSpanSingleton k C (π 1)) ∘ₗ (counit (R := k) (A := H) ∘ₗ A.subtype) := by
        ext ⟨a, ha⟩
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.toSpanSingleton_apply]
        exact h a ha
      calc π.toLinearMap.rTensor H (A.subtype.rTensor H t)
          = (π.toLinearMap ∘ₗ A.subtype).rTensor H t := by
            rw [LinearMap.rTensor_comp]
            rfl
        _ = ((LinearMap.toSpanSingleton k C (π 1)) ∘ₗ
              (counit (R := k) (A := H) ∘ₗ A.subtype)).rTensor H t := by
            rw [hcomp]
        _ = (LinearMap.toSpanSingleton k C (π 1)).rTensor H
              ((counit (R := k) (A := H)).rTensor H (A.subtype.rTensor H t)) := by
            rw [LinearMap.rTensor_comp, LinearMap.rTensor_comp]
            rfl
        _ = (LinearMap.toSpanSingleton k C (π 1)).rTensor H
              ((counit (R := k) (A := H)).rTensor H (comul x)) := by
            rw [ht]
        _ = (LinearMap.toSpanSingleton k C (π 1)).rTensor H (TensorProduct.tmul k (1 : k) x) := by
            rw [Coalgebra.rTensor_counit_comul]
        _ = TensorProduct.tmul k (π 1) x := by
            simp only [LinearMap.rTensor_tmul, LinearMap.toSpanSingleton_apply, one_smul]
  have hR : (∀ x ∈ B, π.toLinearMap.lTensor H (comul x) = TensorProduct.tmul k x (π 1)) ↔
      (∀ x ∈ B, π x = counit (R := k) x • π 1) := by
    constructor
    · intro h x hx
      have hx' := h x hx
      have h1 := congrArg ((TensorProduct.lid k C).toLinearMap ∘ₗ (counit (R := k) (A := H)).rTensor C) hx'
      have hlhs : ((TensorProduct.lid k C).toLinearMap ∘ₗ (counit (R := k) (A := H)).rTensor C)
          (π.toLinearMap.lTensor H (comul x)) = π x := by
        have hswap : ((counit (R := k) (A := H)).rTensor C ∘ₗ π.toLinearMap.lTensor H) (comul x) =
            (π.toLinearMap.lTensor k ∘ₗ (counit (R := k) (A := H)).rTensor H) (comul x) := by
          rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
        change TensorProduct.lid k C (((counit (R := k) (A := H)).rTensor C ∘ₗ
          π.toLinearMap.lTensor H) (comul x)) = π x
        rw [hswap]
        simp only [LinearMap.comp_apply, Coalgebra.rTensor_counit_comul,
          LinearMap.lTensor_tmul, TensorProduct.lid_tmul, one_smul]
        rfl
      have hrhs : ((TensorProduct.lid k C).toLinearMap ∘ₗ (counit (R := k) (A := H)).rTensor C)
          (TensorProduct.tmul k x (π 1)) = counit (R := k) x • π 1 := by
        simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul]
      rw [hlhs, hrhs] at h1
      exact h1
    · intro h x hx
      obtain ⟨t, ht⟩ := hB x hx
      rw [← ht]
      have hcomp : π.toLinearMap ∘ₗ B.subtype =
          (LinearMap.toSpanSingleton k C (π 1)) ∘ₗ (counit (R := k) (A := H) ∘ₗ B.subtype) := by
        ext ⟨b, hb⟩
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.toSpanSingleton_apply]
        exact h b hb
      calc π.toLinearMap.lTensor H (B.subtype.lTensor H t)
          = (π.toLinearMap ∘ₗ B.subtype).lTensor H t := by
            rw [LinearMap.lTensor_comp]
            rfl
        _ = ((LinearMap.toSpanSingleton k C (π 1)) ∘ₗ
              (counit (R := k) (A := H) ∘ₗ B.subtype)).lTensor H t := by
            rw [hcomp]
        _ = (LinearMap.toSpanSingleton k C (π 1)).lTensor H
              ((counit (R := k) (A := H)).lTensor H (B.subtype.lTensor H t)) := by
            rw [LinearMap.lTensor_comp, LinearMap.lTensor_comp]
            rfl
        _ = (LinearMap.toSpanSingleton k C (π 1)).lTensor H
              ((counit (R := k) (A := H)).lTensor H (comul x)) := by
            rw [ht]
        _ = (LinearMap.toSpanSingleton k C (π 1)).lTensor H (TensorProduct.tmul k x (1 : k)) := by
            rw [Coalgebra.lTensor_counit_comul]
        _ = TensorProduct.tmul k x (π 1) := by
            simp only [LinearMap.lTensor_tmul, LinearMap.toSpanSingleton_apply, one_smul]
  have hker : ∀ S : Submodule k H, (1 : H) ∈ S →
      ((∀ x ∈ S, π x = counit (R := k) x • π 1) ↔
        S ⊓ LinearMap.ker (counit (R := k)) ≤ LinearMap.ker π.toLinearMap) := by
    intro S h1S
    constructor
    · intro h x hx
      rw [LinearMap.mem_ker]
      have hc : counit (R := k) x = 0 := LinearMap.mem_ker.mp hx.2
      change π x = 0
      rw [h x hx.1, hc, zero_smul]
    · intro h x hx
      let y : H := x - counit (R := k) x • (1 : H)
      have hyS : y ∈ S := S.sub_mem hx (S.smul_mem _ h1S)
      have hyK : y ∈ LinearMap.ker (counit (R := k)) := by
        rw [LinearMap.mem_ker]
        simp only [y, map_sub, map_smul, Bialgebra.counit_one, smul_eq_mul, mul_one, sub_self]
      have hpy : π y = 0 := LinearMap.mem_ker.mp (h ⟨hyS, hyK⟩)
      have hsub : π x - counit (R := k) x • π 1 = 0 := by
        simpa only [y, map_sub, map_smul] using hpy
      exact sub_eq_zero.mp hsub
  exact ⟨hL, hR, fun h1A => hL.trans (hker A h1A), fun h1B => hR.trans (hker B h1B)⟩
