import OMAStatements.S_oeis_a001542

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a001542.main) := by
  intro h
  obtain ⟨s, hs⟩ := (h 1).mpr (by
    intro a b c hab _ _
    simp only [one_mul]
    omega)
  norm_num at hs
  by_cases hl : s ≤ 1
  · interval_cases s <;> norm_num at hs
  · have h₂ : 2 ≤ s := by omega
    nlinarith
