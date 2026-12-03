import OMAStatements.S_mo_90655

open CategoryTheory Rep in
theorem OMA.solution : type_of% @OMA.S_mo_90655.main := by
  intro k H _ _ _ S
  classical
  refine ⟨⟨Rep.indResAdjunction k S.subtype⟩, ⟨Rep.resIndAdjunction k S⟩,
    ⟨Rep.indCoindNatIso k S⟩, ?_⟩
  intro A hA
  have hc : FiniteDimensional k (coind S.subtype A).V := by
    show FiniteDimensional k (Representation.coindV S.subtype A.ρ)
    infer_instance
  refine ⟨?_, hc⟩
  exact LinearEquiv.finiteDimensional
    (Representation.equivOfIso (Rep.indCoindIso A).symm).toLinearEquiv
