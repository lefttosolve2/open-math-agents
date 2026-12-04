import OMAStatements.S_mse_1501220
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1501220.main := by
  intro a b c d l hb hl
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination hl
  · intro h
    have h0 := congrFun h 0
    simp at h0
    exact hb h0
