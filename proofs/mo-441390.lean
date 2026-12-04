import OMAStatements.S_mo_441390
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_441390.main := by
  intro a b c d e f g h h1 h2 A B Binv
  refine ⟨?_, ?_, ?_⟩
  · simp only [A, B, Binv, Matrix.mul_fin_two, Matrix.trace_fin_two_of]
    ring
  · simp only [A, Matrix.mul_fin_two, Matrix.trace_fin_two_of]
    linear_combination (-2) * h1
  · simp only [B, Binv, Matrix.mul_fin_two, Matrix.one_fin_two]
    have e1 : e * h + f * -g = 1 := by linear_combination h2
    have e2 : e * -f + f * e = 0 := by ring
    have e3 : g * h + h * -g = 0 := by ring
    have e4 : g * -f + h * e = 1 := by linear_combination h2
    rw [e1, e2, e3, e4]
