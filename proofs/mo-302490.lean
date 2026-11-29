import OMAStatements.S_mo_302490
import Mathlib

open OMA.S_mo_302490 in
theorem OMA.solution : type_of% @OMA.S_mo_302490.main := by
  intro x1 x2 x3 x4 y1 y2 y3 y4 e1 e2 e3 e4
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [E, e1, e2, e3, e4, y1, y2, y3, y4, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
    ring
