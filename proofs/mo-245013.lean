import OMAStatements.S_mo_245013

open OMA.S_mo_245013

theorem OMA.solution : type_of% @OMA.S_mo_245013.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp; exact hp.2
  · exact ⟨(0,1), by norm_num [feasible]⟩
  · intro p hp
    refine ⟨(p.1-1,p.2), (p.1+1,p.2), hp, hp, ?_, ?_, ?_⟩
    · intro h
      have hh := congrArg Prod.fst h
      dsimp at hh
      linarith
    · dsimp; ring
    · dsimp; ring