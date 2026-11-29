import OMAStatements.S_mo_199402
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_199402.main := by
  intro n
  induction n with
  | zero =>
    norm_num
  | succ n ih =>
    obtain ⟨h2, h4, h6⟩ := ih
    constructor
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
      rw [h2]
      push_cast
      ring
    constructor
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
      rw [h4]
      push_cast
      ring
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
      rw [h6]
      push_cast
      ring
