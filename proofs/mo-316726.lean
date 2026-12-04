import OMAStatements.S_mo_316726

-- Problem: mo-316726
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_316726.main := by
  constructor
  · intro l m
    constructor
    · rintro ⟨u, v, hu, hv, heq, h⟩
      rw [heq] at h
      have h0 : u * (l - m) = 0 := by linear_combination h
      rcases mul_eq_zero.1 h0 with h' | h'
      · exact absurd h' hu
      · exact sub_eq_zero.1 h'
    · intro hlm
      rw [hlm]
      exact ⟨1, 1, one_ne_zero, one_ne_zero, rfl, by ring⟩
  · intro l u v huv _ hu _
    have h0 : u * (u - 1) = 0 := by linear_combination hu
    rcases mul_eq_zero.1 h0 with h' | h'
    · left; exact ⟨h', huv.trans h'⟩
    · right; have h1 := sub_eq_zero.1 h'; exact ⟨h1, huv.trans h1⟩
