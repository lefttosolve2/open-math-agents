import OMAStatements.S_oeis_a334184

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a334184.main) := fun h => by
  obtain ⟨p, r, f⟩ := h 57 (by decide)
  by_cases p ≤ 2
  exacts [absurd (f 3 (by omega)) (by decide +kernel), absurd (r 2 (by omega)) (by decide +kernel)]
