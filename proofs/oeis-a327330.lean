import OMAStatements.S_oeis_a327330

open OMA.S_oeis_a327330

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a327330.main) := by
  intro h
  have hI : term true 128 = 7273 := by rfl
  have hV : term false 128 = 7277 := by rfl
  have h128 : term true 128 = term false 128 := h 7
  omega
