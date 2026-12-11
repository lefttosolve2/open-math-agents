import OMAStatements.S_mo_180963

theorem OMA.solution : type_of% @OMA.S_mo_180963.main := fun n => by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩ <;> ring_nf <;> omega
