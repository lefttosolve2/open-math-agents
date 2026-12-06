import OMAStatements.S_mo_90655

open CategoryTheory Rep

theorem OMA.solution : type_of% @OMA.S_mo_90655.main := by
  intro k H _ _ _ S
  classical
  refine ⟨⟨indResAdjunction k S.subtype⟩, ⟨resIndAdjunction k S⟩,
    ⟨indCoindNatIso k S⟩, ?_⟩
  intro A hA
  have hC : FiniteDimensional k (coind S.subtype A).V := by
    change FiniteDimensional k (Representation.coindV S.subtype A.ρ)
    infer_instance
  let e := indCoindIso A
  have he : Function.Injective (e.hom.hom.toLinearMap) := by
    intro x y h
    have hc := congrArg (fun f => f.hom x) e.hom_inv_id
    have hd := congrArg (fun f => f.hom y) e.hom_inv_id
    change e.inv.hom (e.hom.hom x) = x at hc
    change e.inv.hom (e.hom.hom y) = y at hd
    change e.hom.hom x = e.hom.hom y at h
    rw [← hc, ← hd, h]
  exact ⟨FiniteDimensional.of_injective e.hom.hom.toLinearMap he, hC⟩
