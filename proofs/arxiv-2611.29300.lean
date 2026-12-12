import OMAStatements.S_arxiv_2611_29300
import Mathlib

open OMA.S_arxiv_2611_29300 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_29300.main := by
  intro R _ A B m n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    push_cast
    have e1 : m + (k + 1 : ℤ) - 1 = m + k := by ring
    have e2 : m + (k : ℤ) + 1 = m + (k + 1) := by ring
    rw [e1, e2]
    ring
