import OMAStatements.S_mo_344209

theorem OMA.solution : type_of% @OMA.S_mo_344209.main := by
  refine ⟨fun u y => ?_, fun u => ⟨fun h => ?_, ?_⟩, ?_⟩
  · rw [show (u ^ 2 - 1) ^ 3 + (u ^ 2 - 1) ^ 2 = ((u ^ 2 - 1) * u) ^ 2 by ring]
    exact sq_eq_sq_iff_eq_or_eq_neg
  · have h2 : (2:ℂ) * ((u ^ 2 - 1) * u) = 0 := by linear_combination h
    have h3 := (mul_eq_zero.mp h2).resolve_left two_ne_zero
    have h4 : (u - 1) * (u + 1) * u = 0 := by linear_combination h3
    rcases mul_eq_zero.mp h4 with h5 | h5
    · rcases mul_eq_zero.mp h5 with h6 | h6
      · exact Or.inr (Or.inl (by linear_combination h6))
      · exact Or.inr (Or.inr (by linear_combination h6))
    · exact Or.inl h5
  · rintro (rfl | rfl | rfl) <;> ring
  · rintro u (rfl | rfl | rfl) <;> norm_num
