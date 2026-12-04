import OMAStatements.S_mo_90655

namespace OMA.P_mo_90655

open OMA.S_mo_90655 CategoryTheory Rep

universe u

theorem solution : type_of% @OMA.S_mo_90655.main.{u} := by
  intro k H _ _ _ S
  classical
  have hfin : S.FiniteIndex := inferInstance
  refine ⟨⟨indResAdjunction.{u} k S.subtype⟩, ?_, ⟨indCoindNatIso.{u} k S⟩, ?_⟩
  · exact ⟨(resCoindAdjunction.{u} k S.subtype).ofNatIsoRight (indCoindNatIso.{u} k S).symm⟩
  · intro A hA
    -- coind S.subtype A is a submodule of (H → A.V), which is finite-dimensional since H is finite and A.V is finite-dimensional!
    have hcoind : FiniteDimensional k (coind S.subtype A).V := by
      let e : (coind S.subtype A).V ≃ₗ[k] (coind S.subtype A).V := LinearEquiv.refl k _
      -- coind S.subtype A has carrier {f : H → A.V | ...}, a submodule of H → A.V!
      have hfin_fun : FiniteDimensional k (H → A.V) := inferInstance
      exact Module.Finite.of_injective (Submodule.subtype _) Subtype.val_injective
    have hind : FiniteDimensional k (ind S.subtype A).V := by
      let iso := (indCoindNatIso.{u} k S).app A
      let _ : Module.Finite k ↑((coindFunctor k S.subtype).obj A) := hcoind
      have hsurj : Function.Surjective iso.inv.hom.toLinearMap := fun y =>
        ⟨iso.hom.hom.toLinearMap y,
          congrArg (fun f : End (ind S.subtype A) => f.hom.toLinearMap y) iso.hom_inv_id⟩
      exact Module.Finite.of_surjective iso.inv.hom.toLinearMap hsurj
    exact ⟨hind, hcoind⟩

end OMA.P_mo_90655

theorem OMA.solution : type_of% @OMA.S_mo_90655.main :=
  OMA.P_mo_90655.solution
