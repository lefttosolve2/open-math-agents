import OMAStatements.S_mo_40600

open OMA.S_mo_40600

private def principalIdeals : Vertex → List Vertex := ![
  [0], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 2, 5, 6, 8, 9], [0, 3, 5, 7, 8, 9],
  [0, 4, 6, 7, 8, 9], [0, 5, 8], [0, 6, 8, 9], [0, 7, 9], [0, 8], [0, 9]]

private def below (a b : Vertex) : Bool := (principalIdeals b).contains a
private def level : Vertex → ℕ := ![0, 4, 3, 3, 3, 2, 2, 2, 1, 1]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_40600.main := by
  refine ⟨below, level, ?_, ?_, ?_, ?_, ?_, ?_, ?_, 8, 9, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
