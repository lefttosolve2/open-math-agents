import OMAStatements.S_mo_228220
import Mathlib

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_228220.main := by
  intro n hn
  simp only [Finset.mem_range] at hn
  interval_cases n
  · decide
  · decide
  · decide
  · decide
  · decide
