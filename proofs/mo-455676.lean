import OMAStatements.S_mo_455676

theorem OMA.solution : type_of% @OMA.S_mo_455676.main := by
  intro m n child
  have h : (Finset.univ.filter (fun i : Fin m => child i = true)).card
      + (Finset.univ.filter (fun i : Fin m => child i = false)).card = m := by
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (fun i => child i = true)
    simpa using h2
  exact ⟨h, fun hn => by omega⟩
