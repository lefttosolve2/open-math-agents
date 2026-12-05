import OMAStatements.S_arxiv_2501_06045

namespace OMA.P_arxiv_2501_06045

open OMA.S_arxiv_2501_06045 TensorProduct Coalgebra

theorem solution : type_of% @OMA.S_arxiv_2501_06045.main := by
  intro k H C _ _ _ _ _ _ _ π _ A B hA hB
  dsimp only
  have hL : (∀ x ∈ A, π.toLinearMap.rTensor H (comul x) = π 1 ⊗ₜ[k] x) ↔
      (∀ x ∈ A, π x = counit (R := k) x • π 1) := by
    constructor
    · intro h x hx
      have h1 := congrArg (fun t => (TensorProduct.rid k C) ((counit (R := k)).lTensor C t)) (h x hx)
      have hlhs : (TensorProduct.rid k C) ((counit (R := k)).lTensor C (π.toLinearMap.rTensor H (comul x))) =
          π x := by
        have hcomp : ((TensorProduct.rid k C).toLinearMap.comp ((counit (R := k)).lTensor C)).comp
            (π.toLinearMap.rTensor H) =
            π.toLinearMap.comp ((TensorProduct.rid k H).toLinearMap.comp ((counit (R := k)).lTensor H)) := by
          apply TensorProduct.ext'
          intro a b
          simp
        have h2 := LinearMap.congr_fun hcomp (comul x)
        have hcounit : (TensorProduct.rid k H) ((counit (R := k)).lTensor H (comul x)) = x := by
          have h0 := LinearMap.congr_fun (Coalgebra.lTensor_counit_comp_comul (R := k) (A := H)) x
          simp only [LinearMap.comp_apply] at h0
          rw [h0]
          simp
        simpa [hcounit] using h2
      have hrhs : (TensorProduct.rid k C) ((counit (R := k)).lTensor C (π 1 ⊗ₜ[k] x)) =
          counit (R := k) x • π 1 := by
        simp
      rw [hlhs, hrhs] at h1
      exact h1
    · intro h x hx
      obtain ⟨y, hy⟩ := hA x hx
      have hcomp : π.toLinearMap.comp A.subtype =
          ((counit (R := k)).comp A.subtype).smulRight (π 1) := by
        ext a
        simp [h a.val a.property]
      have hmap : π.toLinearMap.rTensor H (A.subtype.rTensor H y) = π 1 ⊗ₜ[k] x := by
        have h1 : π.toLinearMap.rTensor H (A.subtype.rTensor H y) =
            (((counit (R := k)).comp A.subtype).smulRight (π 1)).rTensor H y := by
          rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hcomp]
        rw [h1]
        let f : k ⊗[k] H →ₗ[k] C ⊗[k] H :=
          (LinearMap.id (R := k) (M := k) |>.smulRight (π 1)).rTensor H
        have h2 : (((counit (R := k)).comp A.subtype).smulRight (π 1)).rTensor H =
            f.comp (((counit (R := k)).comp A.subtype).rTensor H) := by
          apply TensorProduct.ext'
          intro a b
          simp [f]
        rw [h2, LinearMap.comp_apply, LinearMap.rTensor_comp_apply, hy]
        have hcounit : (counit (R := k)).rTensor H (comul x) = (1 : k) ⊗ₜ[k] x := by
          have h0 := LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := k) (A := H)) x
          simp only [LinearMap.comp_apply] at h0
          exact h0
        rw [hcounit]
        simp [f]
      rw [← hy]
      exact hmap
  have hR : (∀ x ∈ B, π.toLinearMap.lTensor H (comul x) = x ⊗ₜ[k] π 1) ↔
      (∀ x ∈ B, π x = counit (R := k) x • π 1) := by
    constructor
    · intro h x hx
      have h1 := congrArg (fun t => (TensorProduct.lid k C) ((counit (R := k)).rTensor C t)) (h x hx)
      have hlhs : (TensorProduct.lid k C) ((counit (R := k)).rTensor C (π.toLinearMap.lTensor H (comul x))) =
          π x := by
        have hcomp : ((TensorProduct.lid k C).toLinearMap.comp ((counit (R := k)).rTensor C)).comp
            (π.toLinearMap.lTensor H) =
            π.toLinearMap.comp ((TensorProduct.lid k H).toLinearMap.comp ((counit (R := k)).rTensor H)) := by
          apply TensorProduct.ext'
          intro a b
          simp
        have h2 := LinearMap.congr_fun hcomp (comul x)
        have hcounit : (TensorProduct.lid k H) ((counit (R := k)).rTensor H (comul x)) = x := by
          have h0 := LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := k) (A := H)) x
          simp only [LinearMap.comp_apply] at h0
          rw [h0]
          simp
        simpa [hcounit] using h2
      have hrhs : (TensorProduct.lid k C) ((counit (R := k)).rTensor C (x ⊗ₜ[k] π 1)) =
          counit (R := k) x • π 1 := by
        simp
      rw [hlhs, hrhs] at h1
      exact h1
    · intro h x hx
      obtain ⟨y, hy⟩ := hB x hx
      have hcomp : π.toLinearMap.comp B.subtype =
          ((counit (R := k)).comp B.subtype).smulRight (π 1) := by
        ext b
        simp [h b.val b.property]
      have hmap : π.toLinearMap.lTensor H (B.subtype.lTensor H y) = x ⊗ₜ[k] π 1 := by
        have h1 : π.toLinearMap.lTensor H (B.subtype.lTensor H y) =
            (((counit (R := k)).comp B.subtype).smulRight (π 1)).lTensor H y := by
          rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hcomp]
        rw [h1]
        let f : H ⊗[k] k →ₗ[k] H ⊗[k] C :=
          (LinearMap.id (R := k) (M := k) |>.smulRight (π 1)).lTensor H
        have h2 : (((counit (R := k)).comp B.subtype).smulRight (π 1)).lTensor H =
            f.comp (((counit (R := k)).comp B.subtype).lTensor H) := by
          apply TensorProduct.ext'
          intro a b
          simp [f]
        rw [h2, LinearMap.comp_apply, LinearMap.lTensor_comp_apply, hy]
        have hcounit : (counit (R := k)).lTensor H (comul x) = x ⊗ₜ[k] (1 : k) := by
          have h0 := LinearMap.congr_fun (Coalgebra.lTensor_counit_comp_comul (R := k) (A := H)) x
          simp only [LinearMap.comp_apply] at h0
          exact h0
        rw [hcounit]
        simp [f]
      rw [← hy]
      exact hmap
  have hker_iff : ∀ (S : Submodule k H), (1 : H) ∈ S →
      ((∀ x ∈ S, π x = counit (R := k) x • π 1) ↔
        S ⊓ LinearMap.ker (counit (R := k)) ≤ LinearMap.ker π.toLinearMap) := by
    intro S h1S
    constructor
    · intro h x ⟨hxS, hxker⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker] at hxker ⊢
      change π x = 0
      rw [h x hxS, hxker, zero_smul]
    · intro hle x hxS
      let y : H := x - counit (R := k) x • (1 : H)
      have hyS : y ∈ S := S.sub_mem hxS (S.smul_mem _ h1S)
      have hyker : y ∈ LinearMap.ker (counit (R := k)) := by
        rw [LinearMap.mem_ker]
        simp [y, Bialgebra.counit_one]
      have hypi : π y = 0 := hle ⟨hyS, hyker⟩
      simp only [y, map_sub, map_smul] at hypi
      exact sub_eq_zero.mp hypi
  refine ⟨hL, hR, fun h1A => hL.trans (hker_iff A h1A), fun h1B => hR.trans (hker_iff B h1B)⟩

end OMA.P_arxiv_2501_06045

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_06045.main :=
  OMA.P_arxiv_2501_06045.solution
