import OMAStatements.S_mo_404383

theorem OMA.solution : type_of% @OMA.S_mo_404383.main :=
  ⟨id, id, ![0, 0, 2], ![1, 1, 2], fun _ _ => Iff.rfl, by unfold GaloisConnection; decide, fun _ _ => rfl, rfl, by decide⟩
