import OMAReductions.R_Erdos1055_erdos_1055_R1

/-! For each class, the set of its primes is nonempty; if it were bounded above it would have a
largest element, and amplifying that element gives a larger member, a contradiction. -/

theorem OMA.solution : OMA.R_Erdos1055_erdos_1055_R1.H3 := by
  intro hseed hamp r
  apply Set.infinite_of_not_bddAbove
  intro hbdd
  obtain ⟨p, hp⟩ := hseed r
  have hmem := Nat.sSup_mem ⟨p, hp⟩ hbdd
  obtain ⟨q, hq, hqS⟩ := hamp r _ hmem
  have hle := le_csSup hbdd hqS
  omega
