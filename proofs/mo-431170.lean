import OMAStatements.S_mo_431170

-- Problem: mo-431170
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_431170.main := by
  intro a b c
  have h := @Int.gcd_dvd_iff (a:ℤ) (b:ℤ) c
  rw [Int.gcd_natCast_natCast] at h
  rw [h]
  constructor
  · rintro ⟨x, y, hxy⟩; exact ⟨x, y, hxy.symm⟩
  · rintro ⟨x, y, hxy⟩; exact ⟨x, y, hxy.symm⟩
