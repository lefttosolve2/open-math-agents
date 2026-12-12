import OMAStatements.S_oeis_a216442

theorem OMA.solution : type_of% @OMA.S_oeis_a216442.main :=
  Set.infinite_of_injective_forall_mem (f := (17 + 5 ^ ·)) (fun _ _ h => by simpa using h) fun k => ⟨3, 2, k, 4, 0, k, by norm_num⟩
