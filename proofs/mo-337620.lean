import OMAStatements.S_mo_337620

-- Problem: mo-337620
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_337620.main := by
  intro V _ b d
  refine ⟨fun hd h => ?_, fun h => ?_⟩
  · have h0 : OMA.S_mo_337620.transform b d d = 0 := by
      unfold OMA.S_mo_337620.transform
      rw [h]
      simp
    refine ⟨h0, fun hi => hd (hi ?_)⟩
    rw [h0]
    unfold OMA.S_mo_337620.transform
    simp
  · unfold OMA.S_mo_337620.transform
    rw [h, neg_smul, two_smul]
    abel
