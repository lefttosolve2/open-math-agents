import OMAStatements.S_mo_457497

open OMA.S_mo_457497 in
theorem OMA.solution : type_of% @OMA.S_mo_457497.main := by
  refine ⟨?_, ?_⟩
  · unfold valid distance
    decide
  · refine ⟨{![false, false], ![true, false]}, ?_, ?_⟩
    · unfold valid distance
      decide
    · decide
