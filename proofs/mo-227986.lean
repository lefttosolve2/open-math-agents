import OMAStatements.S_mo_227986

namespace OMA.P_mo_227986

theorem solution : type_of% @OMA.S_mo_227986.main := by
  intro C
  refine ⟨max C 0 + 1, by linarith [le_max_right C 0], ?_⟩
  rw [div_lt_one (by linarith [le_max_right C 0])]
  linarith [le_max_left C 0]

end OMA.P_mo_227986

theorem OMA.solution : type_of% @OMA.S_mo_227986.main :=
  OMA.P_mo_227986.solution
