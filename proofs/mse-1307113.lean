import OMAStatements.S_mse_1307113
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1307113.main := by
  intro f g a hf hg h
  apply hg
  have h2 : ContinuousAt (fun x => (f x + g x) - f x) a := h.sub hf
  have e : (fun x => (f x + g x) - f x) = g := by
    funext x
    ring
  rw [e] at h2
  exact h2
