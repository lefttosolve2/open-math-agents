import OMAStatements.S_mse_1009289
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1009289.main := by
  intro f hf
  refine ⟨fun x => max (f x) 0, fun x => max (-f x) 0, hf.max continuous_const, hf.neg.max continuous_const, fun x => le_max_right _ _, fun x => le_max_right _ _, ?_⟩
  funext x
  show f x = max (f x) 0 - max (-f x) 0
  rcases le_total 0 (f x) with hx | hx
  · rw [max_eq_left hx, max_eq_right (by linarith)]
    ring
  · rw [max_eq_right hx, max_eq_left (by linarith)]
    ring
