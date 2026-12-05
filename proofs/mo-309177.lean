import OMAStatements.S_mo_309177
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_309177.main := by
  intro x
  split_ifs with h
  · ext z
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
    nlinarith [sq_nonneg z]
  · have hx : (0 : ℝ) ≤ x + 1 := by linarith [not_lt.mp h]
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_Icc]
    rw [← Real.sq_le hx]
    constructor <;> intro hz <;> linarith
