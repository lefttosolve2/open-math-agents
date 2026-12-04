import OMAStatements.S_mo_434831

theorem OMA.solution : type_of% @OMA.S_mo_434831.main := by
  intro v hv
  refine ⟨?_, fun i j hi hj => ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) ⟨0, Finset.mem_univ _⟩
    rcases le_or_gt 0 (v i) with h | h
    · refine ⟨i, 1, Or.inl rfl, by linarith, by linarith [(abs_le.mp (hv i)).2], fun j => ?_⟩
      have := hi j (Finset.mem_univ _)
      rw [abs_of_nonneg h] at this
      linarith
    · refine ⟨i, -1, Or.inr rfl, by linarith, by linarith [(abs_le.mp (hv i)).1], fun j => ?_⟩
      have := hi j (Finset.mem_univ _)
      rw [abs_of_neg h] at this
      linarith
  · by_contra hne
    have h1 := hi j (Ne.symm hne)
    have h2 := hj i hne
    linarith
