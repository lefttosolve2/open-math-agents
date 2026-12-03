import OMAStatements.S_mo_344209

theorem OMA.solution : type_of% @OMA.S_mo_344209.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro u y
    rw [show (u ^ 2 - 1) ^ 3 + (u ^ 2 - 1) ^ 2 = ((u ^ 2 - 1) * u) ^ 2 by ring]
    exact sq_eq_sq_iff_eq_or_eq_neg
  · intro u
    constructor
    · intro h
      have h2 : u * (u - 1) * (u + 1) = 0 := by linear_combination h / 2
      rcases mul_eq_zero.mp h2 with h3 | h3
      · rcases mul_eq_zero.mp h3 with h4 | h4
        · exact Or.inl h4
        · exact Or.inr (Or.inl (by linear_combination h4))
      · exact Or.inr (Or.inr (by linear_combination h3))
    · rintro (h | h | h) <;> subst h <;> ring
  · rintro u (h | h | h) <;> subst h <;> norm_num
