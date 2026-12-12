import OMAStatements.S_oeis_a354753

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a354753.main) := fun h =>
  absurd (h.2.1 (by simp : 2 ∈ {n : ℕ | 0 < n}) (by simp : 3 ∈ {n : ℕ | 0 < n}) (by decide)) (by decide)
