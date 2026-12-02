import OMAStatements.S_oeis_a334184

-- Michael De Vlieger's counterexample at 57 has a valley at level 3.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a334184.main) := by
  intro h
  obtain ⟨p, hi, hd⟩ := h 57 (by decide)
  by_cases hp : 2 < p
  · exact (show _ → False by decide +kernel) (hi 2 hp)
  · exact (show _ → False by decide +kernel) (hd 3 (by omega))
