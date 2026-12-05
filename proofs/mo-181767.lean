import OMAStatements.S_mo_181767

namespace OMA.P_mo_181767

open OMA.S_mo_181767

theorem solution : type_of% @OMA.S_mo_181767.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · intro v
    fin_cases v <;> decide
  · intro v w h
    decide +revert
  · intro v w hne hnot
    decide +revert

end OMA.P_mo_181767

theorem OMA.solution : type_of% @OMA.S_mo_181767.main :=
  OMA.P_mo_181767.solution
