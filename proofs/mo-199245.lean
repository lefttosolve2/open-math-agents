import OMAStatements.S_mo_199245

theorem OMA.solution : type_of% @OMA.S_mo_199245.main := by
  intro x y
  constructor
  · rintro ⟨h1, h2⟩
    subst h1
    have h3 : (y - 2) * (y + 1) * (y + 1) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp h3 with h4 | h4
    · rcases mul_eq_zero.mp h4 with h5 | h5
      · left
        exact ⟨by linear_combination (y + 2) * h5, by linear_combination h5⟩
      · right
        exact ⟨by linear_combination (y - 1) * h5, by linear_combination h5⟩
    · right
      exact ⟨by linear_combination (y - 1) * h4, by linear_combination h4⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
