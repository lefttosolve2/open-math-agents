import OMAStatements.S_mo_434831

theorem OMA.solution : type_of% @OMA.S_mo_434831.main := by
  intro v hv
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) Finset.univ_nonempty
  have hall (j) := hi j (Finset.mem_univ j)
  constructor
  · by_cases h : 0 ≤ v i
    · exact ⟨i, 1, Or.inl rfl, by simpa, by simpa [abs_of_nonneg h] using hv i,
        fun j => by simpa [abs_of_nonneg h] using hall j⟩
    · have h' := le_of_lt (lt_of_not_ge h)
      exact ⟨i, -1, Or.inr rfl, by simpa using neg_nonneg.mpr h',
        by simpa [abs_of_nonpos h'] using hv i,
        fun j => by simpa [abs_of_nonpos h'] using hall j⟩
  · intro i j hi hj
    by_contra h
    exact (hi j (Ne.symm h)).not_gt (hj i h)
