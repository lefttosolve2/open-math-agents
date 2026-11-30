import OMAStatements.S_mo_491065

open OMA.S_mo_491065

/-- The least accepted value at any finite context; only the singleton
thresholds at 2,3 and the empty-context convention depart from minimum. -/
private def threshold (s : Finset Value) : Value :=
  if 0 ∈ s then 0 else if 1 ∈ s then 1 else if s = {2} then 1 else
  if 2 ∈ s then 2 else if 3 ∈ s then 2 else 1

private def entails (s : Finset Value) (a : Value) : Prop := threshold s ≤ a

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
theorem OMA.solution : type_of% @OMA.S_mo_491065.main := by
  refine ⟨entails, ?_, ⟨{2}, 3, 1, ?_, ?_⟩, ⟨3, 2, 1, ?_, ?_, ?_⟩⟩
  · unfold Rules entails
    decide
  all_goals unfold entails; decide
