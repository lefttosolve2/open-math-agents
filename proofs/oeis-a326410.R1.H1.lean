import OMAReductions.R_oeis_a326410_R1

/-- At the positive index 2 the unrestricted adjacency relation also sees
label 0, whereas every entry of the proposed enumeration is positive. -/
theorem OMA.disproof : ¬ OMA.R_oeis_a326410_R1.H1 := by
  intro geometry
  obtain ⟨v, _, positive, _, neighbors⟩ := geometry 2
  have adjacent : OMA.S_oeis_a326410.adj 0 2 := by decide
  obtain ⟨i, hi⟩ := (neighbors 0).mp adjacent
  have hp := positive i
  omega
