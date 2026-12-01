import OMAReductions.R_oeis_a324309_R1

theorem OMA.solution : OMA.R_oeis_a324309_R1.H2 := by
  intro n hn m hm
  obtain ⟨h10, d, hd⟩ := hm
  by_contra h
  push_neg at h
  interval_cases m
  · exact h10 (dvd_zero 10)
  · rw [one_pow] at hd
    have := hd.length_le
    simp at this
