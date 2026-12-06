import OMAStatements.S_mse_1946491
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1946491.main := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  have h2 := congrFun hg 2
  have h3 := congrFun hg 3
  simp [Finset.sum_apply, Fin.sum_univ_four] at h0 h1 h2 h3
  have e0 : g 0 = 0 := by linarith
  have e1 : g 1 = 0 := by linarith
  have e2 : g 2 = 0 := by linarith
  have e3 : g 3 = 0 := by linarith
  intro i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact e3
