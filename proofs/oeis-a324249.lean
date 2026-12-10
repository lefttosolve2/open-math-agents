import OMAStatements.S_oeis_a324249

open OMA.S_oeis_a324249

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_oeis_a324249.main := by
  refine ⟨?_, by decide, by decide, ?_, ?_⟩
  · decide
  · unfold DropsAt
    decide
  · refine ⟨27, 283, 37, 15, by decide, by decide, by decide, by decide, by decide, ?_, ?_, by decide⟩
    · unfold DropsAt
      decide
    · unfold DropsAt
      decide
