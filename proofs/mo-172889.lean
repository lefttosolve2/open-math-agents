import OMAStatements.S_mo_172889

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_172889.main) := by
  intro h
  have h1 := (h Unit () (fun _ _ => ())).1
  exact List.cons_ne_nil _ _ h1
