import OMAStatements.S_mo_407386
import Mathlib.Tactic.IntervalCases

open OMA.S_mo_407386

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_407386.main := by
  intro l hl k hlt hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    interval_cases k <;> (revert hk; decide)
