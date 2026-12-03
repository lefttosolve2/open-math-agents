import OMAStatements.S_mo_342501

theorem OMA.solution : type_of% @OMA.S_mo_342501.main := by
  intro E _ _ f hs
  obtain ⟨v, hv⟩ := hs 1
  let g := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  exact ⟨g, fun y => by simp [g, hv], g.uniformContinuous⟩
