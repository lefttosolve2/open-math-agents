import OMAStatements.S_arxiv_2212_06248

open OMA.S_arxiv_2212_06248

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_06248.main := by
  intro n L
  constructor
  · constructor
    · intro h y x
      obtain ⟨u, hu, hm⟩ := h (x - y)
      exact ⟨u, hu, by simpa only [sub_add_eq_add_sub] using hm⟩
    · intro h x
      simpa only [sub_zero] using h 0 x
  · constructor
    · intro h y
      simpa only [zero_add] using h y 0
    · intro h y x
      obtain ⟨u, hu, hm⟩ := h (y - x)
      refine ⟨u, hu, ?_⟩
      rwa [sub_sub_eq_add_sub, add_comm u x] at hm
