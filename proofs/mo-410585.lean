import OMAStatements.S_mo_410585
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_410585.main := by
  intro n
  have h : ∑ k ∈ Finset.range n, ((k : ℚ) + 1) = n * (n + 1) / 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [h]
  ring
