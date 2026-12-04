import OMAStatements.S_mo_90655

-- Problem: mo-90655
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_90655.main := by
  intro k H _ _ _ S
  classical
  refine ⟨⟨Rep.indResAdjunction k S.subtype⟩, ⟨Rep.resIndAdjunction k S⟩, ⟨Rep.indCoindNatIso k S⟩,
    fun A hA => ?_⟩
  have h2 : FiniteDimensional k (Rep.coind S.subtype A).V := by
    have h3 : FiniteDimensional k (H → A.V) := inferInstance
    exact FiniteDimensional.finiteDimensional_submodule (Representation.coindV S.subtype A.ρ)
  refine ⟨?_, h2⟩
  have hinj : Function.Injective (Rep.indToCoind A) := by
    intro x y hxy
    have h4 := congrArg (Rep.coindToInd A) hxy
    have e := Rep.indToCoind_coindToInd A
    have ex := LinearMap.congr_fun e x
    have ey := LinearMap.congr_fun e y
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at ex ey
    rw [← ex, ← ey]
    exact h4
  exact FiniteDimensional.of_injective (Rep.indToCoind A) hinj
