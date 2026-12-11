import OMAStatements.S_mo_409747

open OMA.S_mo_409747 in
theorem OMA.solution : type_of% @OMA.S_mo_409747.main := by
  refine ⟨fun _ _ _ => ?_, fun _ _ => ?_, rfl, rfl, rfl⟩ <;> simp only [fmul, Prod.mk.injEq] <;> exact ⟨by ring, by ring, by ring⟩
