import OMAStatements.S_mo_235203

theorem OMA.solution : type_of% @OMA.S_mo_235203.main :=
  ⟨fun a => by simp [Complex.ext_iff], fun z => ⟨fun h => by_contra fun hz => by simpa using h 1 (-z) (Ne.isUnit (neg_ne_zero.2 hz)), fun h => by simp [h]⟩⟩
