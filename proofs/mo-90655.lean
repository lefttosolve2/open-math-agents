import OMAStatements.S_mo_90655

open CategoryTheory Rep

universe u

theorem OMA.solution : type_of% @OMA.S_mo_90655.main := by
  intro k H _ _ _ S
  classical
  have : Fintype H := Fintype.ofFinite H
  have : S.FiniteIndex := Subgroup.finiteIndex_of_finite
  refine ⟨⟨indResAdjunction k S.subtype⟩, ⟨resIndAdjunction k S⟩, ⟨indCoindNatIso k S⟩, ?_⟩
  intro A hA
  have hc : FiniteDimensional k (coind S.subtype A).V := by
    dsimp [coind]
    infer_instance
  refine ⟨?_, hc⟩
  have e := indCoindIso (k := k) A
  exact Module.Finite.of_surjective e.inv.hom.toLinearMap (fun x => ⟨e.hom.hom x, by simp⟩)
