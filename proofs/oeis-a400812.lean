import OMAStatements.S_oeis_a400812

theorem OMA.solution : type_of% @OMA.S_oeis_a400812.main := fun n h => by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  rfl
