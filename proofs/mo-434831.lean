import OMAStatements.S_mo_434831

theorem OMA.solution : type_of% @OMA.S_mo_434831.main := by
  intro v hv
  constructor
  · obtain ⟨i, hi⟩ := Finite.exists_max (fun j : Fin 3 => |v j|)
    have hs : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ e * v i = |v i| := by
      by_cases h : 0 ≤ v i
      · exact ⟨1, Or.inl rfl, by rw [one_mul, abs_of_nonneg h]⟩
      · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, abs_of_nonpos (le_of_lt (lt_of_not_ge h))]⟩
    obtain ⟨e, he, habs⟩ := hs
    exact ⟨i, e, he, habs.symm ▸ abs_nonneg _, habs.symm ▸ hv i,
      fun j => habs.symm ▸ hi j⟩
  · intro i j hi hj
    by_contra h
    exact lt_asymm (hi j (Ne.symm h)) (hj i h)
