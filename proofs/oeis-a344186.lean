import OMAStatements.S_oeis_a344186

open OMA.S_oeis_a344186

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a344186.main) := by
  intro h
  exact h 5 2 1 (by decide) (by decide) (by exact ⟨0, rfl⟩) (by decide)
