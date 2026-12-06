import OMAStatements.S_mo_199245

theorem OMA.solution : type_of% @OMA.S_mo_199245.main := by
  intro x y
  constructor
  · intro ⟨h1, h2⟩
    subst h1
    have hA : (y ^ 2 - 2) * y - 2 - y = 0 := by linear_combination h2
    have e : (y ^ 2 - 2) * y - 2 - y = y ^ 3 - 3 * y - 2 := by ring
    have hroot : y ^ 3 - 3 * y - 2 = 0 := by linear_combination hA - e
    have hfac : y ^ 3 - 3 * y - 2 = (y - 2) * (y + 1) ^ 2 := by ring
    rw [hfac] at hroot
    have hy : y = 2 ∨ y = -1 := by
      rcases mul_eq_zero.mp hroot with h | h
      · left
        have : y - 2 = 0 := h
        linear_combination this
      · right
        have h2' : y + 1 = 0 := by
          have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
          exact this
        linear_combination h2'
    rcases hy with rfl | rfl
    · left
      exact ⟨by norm_num, rfl⟩
    · right
      exact ⟨by norm_num, rfl⟩
  · intro h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨by norm_num, by norm_num⟩
