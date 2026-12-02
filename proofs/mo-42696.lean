import OMAStatements.S_mo_42696

theorem OMA.solution : type_of% @OMA.S_mo_42696.main :=
  fun n x => by
    have h := Polynomial.bernoulli_eval_one_add n x
    simpa [add_comm] using h
