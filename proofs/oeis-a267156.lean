import OMAStatements.S_oeis_a267156

-- The new central digit at row 10 breaks the proposed recurrence.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a267156.main) := by
  intro h
  exact absurd (h.2.1 10 (by decide)) (by decide)
