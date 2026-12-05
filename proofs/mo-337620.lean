import OMAStatements.S_mo_337620

-- Problem: mo-337620
-- Upstream: formal-conjectures statements/mo-337620.lean (declaration OMA.S_mo_337620.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. b(d,d) = -1 makes d go to 0, as does 0, so not injective; b(d,d) = -2 gives d - 2d = -d.
-/

theorem OMA.solution : type_of% @OMA.S_mo_337620.main := by
  intro V _ b d
  refine ⟨fun hd h => ?_, fun h => ?_⟩
  · have e : OMA.S_mo_337620.transform b d d = 0 := by
      simp [OMA.S_mo_337620.transform, h]
    refine ⟨e, fun hinj => hd (hinj (e.trans ?_))⟩
    simp [OMA.S_mo_337620.transform]
  · simp only [OMA.S_mo_337620.transform, h]
    rw [neg_smul, two_smul]
    abel
