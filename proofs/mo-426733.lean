import OMAStatements.S_mo_426733

open OMA.S_mo_426733 in
theorem OMA.solution : type_of% @OMA.S_mo_426733.main := by
  intro p hp
  simp at hp
  rcases hp with rfl | rfl <;> exact ⟨_, _, _, rfl, by unfold IsPartner; decide +kernel⟩
