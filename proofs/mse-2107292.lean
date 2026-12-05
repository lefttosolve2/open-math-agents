import OMAStatements.S_mse_2107292
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2107292.main := by
  intro a b c ha hb hc h
  refine ⟨min a b, a - min a b, le_min ha hb, by linarith [min_le_left a b], by ring, min_le_right _ _, ?_⟩
  rcases le_total a b with h1 | h1
  · rw [min_eq_left h1]; linarith
  · rw [min_eq_right h1]; linarith
