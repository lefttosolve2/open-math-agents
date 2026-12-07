import OMAStatements.S_mse_2953447
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2953447.main := by
  intro n u v w h
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hg
  have key := h ![g 0 + g 1, g 0 + 2 * g 2, -3 * g 1 - 3 * g 2] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (norm := module) hg)
  have e0 := key 0
  have e1 := key 1
  have e2 := key 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at e0 e1 e2
  have hc : g 2 = 0 := by linarith
  have hb : g 1 = 0 := by linarith
  have ha : g 0 = 0 := by linarith
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
