import OMAStatements.S_mo_489088

namespace OMA.P_mo_489088

open OMA.S_mo_489088 CStarModule
open scoped ComplexOrder

theorem solution : type_of% @OMA.S_mo_489088.main := by
  intro A E _ _ _ _ _ _ _ _ P Q _ hQ D Dadj hadj a haP
  constructor
  · intro x hax
    let z : E := D ⟨a • (x : E), hax⟩ - a • D x
    have hzero_Q : ∀ y : E, y ∈ (Q : Set E) → inner A z y = 0 := by
      intro y hy
      dsimp only [z]
      rw [CStarModule.inner_sub_left, hadj ⟨a • (x : E), hax⟩ ⟨y, hy⟩,
        CStarModule.inner_op_smul_left, ← hadj x ⟨y, hy⟩,
        CStarModule.inner_op_smul_left, sub_self]
    have hcont : Continuous (fun y : E => inner A z y) :=
      CStarModule.continuous_inner.comp (continuous_const.prodMk continuous_id)
    have hzero_all : ∀ y : E, inner A z y = 0 := by
      have hcl : Set.univ ⊆ {y : E | inner A z y = 0} :=
        hQ.closure_eq ▸ closure_minimal hzero_Q (isClosed_eq hcont continuous_const)
      exact fun y => hcl trivial
    have hnorm : ‖z‖ = 0 := by
      rw [CStarModule.norm_eq_sqrt_norm_inner_self (A := A), hzero_all z, norm_zero, Real.sqrt_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · intro L
    let C : (P.comap (L a).toLinearMap ⊓ P : Submodule ℂ E) →ₗ[ℂ] E :=
      { toFun := fun x => D ⟨L a x.val, x.property.1⟩ - L a (D ⟨x.val, x.property.2⟩)
        map_add' := fun x y => by
          have h1 : (⟨L a (x + y).val, (x + y).property.1⟩ : P) =
              ⟨L a x.val, x.property.1⟩ + ⟨L a y.val, y.property.1⟩ := by
            ext; simp [map_add]
          have h2 : (⟨(x + y).val, (x + y).property.2⟩ : P) =
              ⟨x.val, x.property.2⟩ + ⟨y.val, y.property.2⟩ := rfl
          rw [h1, h2, map_add, map_add, map_add]
          abel
        map_smul' := fun c x => by
          have h1 : (⟨L a (c • x).val, (c • x).property.1⟩ : P) =
              c • ⟨L a x.val, x.property.1⟩ := by
            ext; simp [map_smul]
          have h2 : (⟨(c • x).val, (c • x).property.2⟩ : P) =
              c • ⟨x.val, x.property.2⟩ := rfl
          rw [h1, h2, map_smul, map_smul, map_smul, RingHom.id_apply, smul_sub] }
    refine ⟨C, fun _ => rfl, fun C' hC' => ?_⟩
    ext x
    exact hC' x

end OMA.P_mo_489088

theorem OMA.solution : type_of% @OMA.S_mo_489088.main :=
  OMA.P_mo_489088.solution
