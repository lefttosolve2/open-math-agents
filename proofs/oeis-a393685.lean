import OMAStatements.S_oeis_a393685

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a393685.main) := fun ⟨_, _, h⟩ => by
  obtain ⟨e, he, h0⟩ := (h 0).1 (by simp)
  have := Nat.le_self_pow he.ne' 3
  omega
