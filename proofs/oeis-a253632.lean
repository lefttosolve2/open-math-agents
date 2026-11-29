import OMAStatements.S_oeis_a253632

open OMA.S_oeis_a253632

private theorem witness : good 6 5 := by
  refine ⟨by decide, ?_⟩
  intro k hk
  interval_cases k <;> decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a253632.main) := by
  intro h
  exact h.2 6 (by decide) (by decide) ⟨5, by decide, by decide, witness⟩