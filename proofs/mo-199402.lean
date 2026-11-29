import OMAStatements.S_mo_199402
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_199402.main := by
  intro n
  induction n with
  | zero =>
      norm_num
  | succ n ih =>
      rcases ih with ⟨h2, h4, h6⟩
      have hn : 1 ≤ n + 1 := by omega
      simp only [Finset.sum_Icc_succ_top hn]
      push_cast
      constructor
      · rw [h2]
        ring
      · constructor
        · rw [h4]
          ring
        · rw [h6]
          ring
