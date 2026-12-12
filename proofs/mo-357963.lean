import OMAStatements.S_mo_357963
import Mathlib
open OMA.S_mo_357963

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem OMA.solution : type_of% @OMA.S_mo_357963.main := by
  have h6 : delta 6 = 4 := by decide
  have h4 : delta 4 = 1 := by decide
  have h1 : delta 1 = 0 := by decide
  have h12 : delta 12 = 17 := by decide
  have h17 : delta 17 = 0 := by decide
  refine ⟨h6, h4, h1, h12, h17, ?_⟩
  intro n hlow hup
  interval_cases n <;> decide
