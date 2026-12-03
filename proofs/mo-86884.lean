import OMAStatements.S_mo_86884

open OMA.S_mo_86884

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_86884.main := by
  exact ⟨⟨6, by decide⟩, ⟨5, by decide⟩⟩
