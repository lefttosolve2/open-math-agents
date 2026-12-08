import OMAStatements.S_mo_140365
import Mathlib

open TensorProduct OMA.S_mo_140365

theorem OMA.solution : type_of% @OMA.S_mo_140365.main := by
  constructor
  · intro K A _ _ alg d e
    constructor
    · intro h
      letI C : Coalgebra K A :=
        { comul := d.toLinearMap
          counit := e.toLinearMap
          coassoc := h.1
          rTensor_counit_comp_comul := h.2.1
          lTensor_counit_comp_comul := h.2.2 }
      exact ⟨Bialgebra.mk' K A (map_one e) (map_mul e _ _) (map_one d) (map_mul d _ _), rfl,
        HEq.rfl, HEq.rfl⟩
    · rintro ⟨b, hb, h1, h2⟩
      subst hb
      have e1 : b.toCoalgebra.toCoalgebraStruct.comul = d.toLinearMap := eq_of_heq h1
      have e2 : b.toCoalgebra.toCoalgebraStruct.counit = e.toLinearMap := eq_of_heq h2
      unfold ComonoidLaws
      simp only
      rw [← e1, ← e2]
      exact ⟨b.toCoalgebra.coassoc, b.toCoalgebra.rTensor_counit_comp_comul,
        b.toCoalgebra.lTensor_counit_comp_comul⟩
  · intro K A _ _ b
    constructor
    · rintro ⟨h, hb⟩
      subst hb
      refine ⟨HopfAlgebra.antipodeAlgHomOp K A, ?_⟩
      have hS : ((MulOpposite.opLinearEquiv K : A ≃ₗ[K] Aᵐᵒᵖ).symm.toLinearMap ∘ₗ
          (HopfAlgebra.antipodeAlgHomOp K A).toLinearMap) = HopfAlgebra.antipode K := by
        ext x; rfl
      rw [hS]
      intro a
      exact ⟨HopfAlgebra.mul_antipode_rTensor_comul_apply a,
        HopfAlgebra.mul_antipode_lTensor_comul_apply a⟩
    · rintro ⟨s, hs⟩
      let S : A →ₗ[K] A :=
        (MulOpposite.opLinearEquiv K : A ≃ₗ[K] Aᵐᵒᵖ).symm.toLinearMap ∘ₗ s.toLinearMap
      let H : HopfAlgebra K A :=
        { toBialgebra := b
          antipode := S
          mul_antipode_rTensor_comul := LinearMap.ext fun a => (hs a).1
          mul_antipode_lTensor_comul := LinearMap.ext fun a => (hs a).2 }
      exact ⟨H, rfl⟩
