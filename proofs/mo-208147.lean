import OMAStatements.S_mo_208147
-- Credit: @Oceanswave

theorem OMA.solution : type_of% @OMA.S_mo_208147.main := by
  intro a b n
  rw [Int.gcd_dvd_iff]
  exact ⟨fun ⟨x, y, h⟩ => ⟨x, y, h.symm⟩, fun ⟨x, y, h⟩ => ⟨x, y, h.symm⟩⟩
