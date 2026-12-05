import OMAStatements.S_mo_434831

-- Problem: mo-434831
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_434831.main := by
  intro v hv
  constructor
  · obtain ⟨i, -, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3)) (fun i => |v i|)
      Finset.univ_nonempty
    rcases le_total 0 (v i) with h | h
    · refine ⟨i, 1, Or.inl rfl, by linarith, ?_, fun j => ?_⟩
      · have h1 := hv i
        rw [abs_of_nonneg h] at h1
        linarith
      · have h2 := hi j (Finset.mem_univ j)
        rw [abs_of_nonneg h] at h2
        linarith
    · refine ⟨i, -1, Or.inr rfl, by linarith, ?_, fun j => ?_⟩
      · have h1 := hv i
        rw [abs_of_nonpos h] at h1
        linarith
      · have h2 := hi j (Finset.mem_univ j)
        rw [abs_of_nonpos h] at h2
        linarith
  · intro i j hi hj
    by_contra hne
    have h1 := hi j (Ne.symm hne)
    have h2 := hj i hne
    linarith
