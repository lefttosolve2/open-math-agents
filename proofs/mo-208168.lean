import OMAStatements.S_mo_208168

theorem OMA.solution : type_of% @OMA.S_mo_208168.main := fun n L h hh =>
  ⟨fun _ => id, fun q p => if q = 0 then h p else fun _ => 0, fun _ => .id, fun q p => by dsimp only; split_ifs; exacts [hh p, .const' 0],
    by simp [Fin.sum_univ_succ]⟩
