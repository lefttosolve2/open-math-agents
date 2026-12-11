import OMAStatements.S_mo_153608

theorem OMA.solution : type_of% @OMA.S_mo_153608.main := by
  intro U V B _ _ _ _ _ _ ι mul S SB d dB p q β hinj hstar hleib A hA
  refine ⟨- SB (dB (SB β)), fun u => ⟨rfl, ?_⟩, fun b hb => (hb 0).1⟩
  rw [map_neg, LinearMap.neg_apply, hstar, hleib, hA, hA, hstar]
  simp
  abel
