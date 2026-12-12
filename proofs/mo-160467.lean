import OMAStatements.S_mo_160467

theorem OMA.solution : type_of% @OMA.S_mo_160467.main := by
  intro α β i j _ _ _ _ _
  have identity :
      α ^ i * β ^ j - α ^ j * β ^ i + β ^ i - β ^ j + α ^ j - α ^ i =
        (α ^ i - 1) * (β ^ j - 1) - (β ^ i - 1) * (α ^ j - 1) := by ring
  refine ⟨identity, ?_⟩
  rw [identity]
  constructor
  · intro det
    by_cases hi : α ^ i - 1 ≠ 0 ∨ β ^ i - 1 ≠ 0
    · refine ⟨β ^ i - 1, -(α ^ i - 1), ?_, by ring, ?_⟩
      · rcases hi with ha | hb
        · exact Or.inr (neg_ne_zero.mpr ha)
        · exact Or.inl hb
      · linear_combination -det
    · push Not at hi
      obtain ⟨ha, hb⟩ := hi
      by_cases hj : α ^ j - 1 ≠ 0 ∨ β ^ j - 1 ≠ 0
      · refine ⟨β ^ j - 1, -(α ^ j - 1), ?_, ?_, by ring⟩
        · rcases hj with hc | hd
          · exact Or.inr (neg_ne_zero.mpr hc)
          · exact Or.inl hd
        · rw [sub_eq_zero.mp ha, sub_eq_zero.mp hb]
          ring
      · push Not at hj
        exact ⟨1, 0, Or.inl one_ne_zero, by simpa using sub_eq_zero.mp ha,
          by simpa using sub_eq_zero.mp hj.1⟩
  · rintro ⟨a, b, hab, hi, hj⟩
    rcases hab with ha | hb
    · apply (mul_eq_zero.mp ?_).resolve_left ha
      linear_combination (β ^ j - 1) * hi - (β ^ i - 1) * hj
    · apply (mul_eq_zero.mp ?_).resolve_left hb
      linear_combination (α ^ i - 1) * hj - (α ^ j - 1) * hi
