import OMAStatements.S_mo_509860

theorem OMA.solution : type_of% @OMA.S_mo_509860.main :=
  ⟨fun _ => 0, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨Prod.snd, Prod.snd, contDiff_snd, contDiff_snd, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => Subsingleton.elim _ _⟩⟩
