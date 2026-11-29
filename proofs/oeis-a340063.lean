import OMAStatements.S_oeis_a340063

open OMA.S_oeis_a340063

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a340063.main) := by
  rintro ⟨a, ha, _, hr⟩
  have hm : a 1 ∈ Set.range a := ⟨1, rfl⟩
  rw [hr, ha.2.2.1] at hm
  exact (lt_irrefl 1) hm
