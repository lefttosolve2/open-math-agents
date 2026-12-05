import OMAStatements.S_mo_455676

theorem OMA.solution : type_of% @OMA.S_mo_455676.main := by
  intro m n child
  dsimp only
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m))) (fun i => child i = true)
  have hs : (Finset.univ.filter (fun i => child i = true)).card +
      (Finset.univ.filter (fun i => child i = false)).card = m := by
    simpa using h
  exact ⟨hs, fun hn => by omega⟩