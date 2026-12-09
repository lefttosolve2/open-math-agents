import OMAStatements.S_mo_357963

open OMA.S_mo_357963

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_357963.main := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro n hn h60
  interval_cases n <;> decide
