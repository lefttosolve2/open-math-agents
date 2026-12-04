import OMAStatements.S_mo_344209

-- Proof against a statement another account has sent (pull request 146386); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344209.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_344209.main := by
  refine ⟨fun u y => ?_, fun u => ?_, ?_⟩
  · have : (u ^ 2 - 1) ^ 3 + (u ^ 2 - 1) ^ 2 = ((u ^ 2 - 1) * u) ^ 2 := by ring
    rw [this]
    exact sq_eq_sq_iff_eq_or_eq_neg
  · constructor
    · intro h
      have h2 : u * ((u - 1) * (u + 1)) = 0 := by linear_combination h / 2
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact Or.inl h3
      · rcases mul_eq_zero.mp h3 with h4 | h4
        · exact Or.inr (Or.inl (by linear_combination h4))
        · exact Or.inr (Or.inr (by linear_combination h4))
    · rintro (rfl | rfl | rfl) <;> ring
  · intro u
    rintro (rfl | rfl | rfl) <;> norm_num
