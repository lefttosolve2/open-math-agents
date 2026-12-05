import OMAStatements.S_mo_90655

open OMA.S_mo_90655

namespace OMA.P_mo_90655
end OMA.P_mo_90655

open CategoryTheory Rep in
theorem OMA.solution : type_of% @OMA.S_mo_90655.main := by
  classical
  intro k H _ _ _ S
  refine ⟨⟨indResAdjunction k S.subtype⟩, ⟨resIndAdjunction k S⟩, ⟨indCoindNatIso k S⟩, ?_⟩
  intro A hA
  have h2 : FiniteDimensional k (coind S.subtype A).V := by
    change FiniteDimensional k (Representation.coindV S.subtype A.ρ)
    infer_instance
  refine ⟨?_, h2⟩
  exact Module.Finite.equiv (LinearEquiv.ofLinearMap (indToCoind A) (coindToInd A)
    (coindToInd_indToCoind A) (indToCoind_coindToInd A)).symm
