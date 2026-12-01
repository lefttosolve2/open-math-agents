import OMAStatements.S_arxiv_2212_06248

-- Cubiquity equivalences: translate lattice representatives; original statement credit preserved.
theorem OMA.solution : type_of% @OMA.S_arxiv_2212_06248.main := by
  intro n L
  constructor
  · constructor
    · intro h y x
      obtain ⟨u, hu, hlu⟩ := h (x - y)
      refine ⟨u, hu, ?_⟩
      convert hlu using 1 <;> abel
    · intro h x
      simpa using h 0 x
  · constructor
    · intro h y
      simpa using h y 0
    · intro h y x
      obtain ⟨u, hu, hlu⟩ := h (y - x)
      refine ⟨u, hu, ?_⟩
      convert hlu using 1 <;> abel

