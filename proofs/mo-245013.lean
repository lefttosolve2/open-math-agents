import OMAStatements.S_mo_245013

open OMA.S_mo_245013

theorem OMA.solution : type_of% @OMA.S_mo_245013.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    exact hp.2
  · refine ⟨(0, 1), ?_, rfl⟩
    norm_num [feasible]
  · intro p hp
    refine ⟨(p.1 + 1, p.2), (p.1 - 1, p.2), hp, hp, ?_, ?_, ?_⟩
    · intro h
      have hfst : p.1 + 1 = p.1 - 1 := congrArg Prod.fst h
      linarith
    · dsimp
      ring
    · dsimp
      ring
