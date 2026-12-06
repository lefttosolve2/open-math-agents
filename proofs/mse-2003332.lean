import OMAStatements.S_mse_2003332
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2003332.main := by
  have hli : LinearIndependent ℝ ![![(1 : ℝ), 1, 4], ![1, 1, 3], ![1, -1, 2]] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    have h2 := congrFun hg 2
    simp [Finset.sum_apply, Fin.sum_univ_three] at h0 h1 h2
    have a2 : g 2 = 0 := by linarith
    have a0 : g 0 = 0 := by linarith
    have a1 : g 1 = 0 := by linarith
    intro i
    fin_cases i
    · exact a0
    · exact a1
    · exact a2
  exact ⟨hli, hli.span_eq_top_of_card_eq_finrank (by simp)⟩
