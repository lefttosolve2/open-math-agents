import OMAStatements.S_mo_309177
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_309177.main := by
  intro x
  split_ifs with h
  · ext z
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
    nlinarith [sq_nonneg z]
  · ext z
    simp only [Set.mem_setOf_eq, Set.mem_Icc]
    rw [show (z ^ 2 - 1 ≤ x ↔ z ^ 2 ≤ x + 1) from ⟨fun h => by linarith, fun h => by linarith⟩,
      Real.sq_le (by linarith)]
