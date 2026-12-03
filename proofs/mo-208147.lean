import OMAStatements.S_mo_208147

theorem OMA.solution : type_of% @OMA.S_mo_208147.main := by
  intro a b n
  rw [Int.gcd_dvd_iff]
  constructor <;> rintro ⟨x, y, h⟩ <;> exact ⟨x, y, h.symm⟩
