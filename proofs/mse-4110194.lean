import OMAStatements.S_mse_4110194
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4110194.main := by
  intro h
  have h0 := (h Bool (fun b => b = true) (fun b => b = false)).mp (fun b => by cases b <;> simp)
  rcases h0 with h1 | h1
  · have h2 := h1 false
    simp at h2
  · have h2 := h1 true
    simp at h2
