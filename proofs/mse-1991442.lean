import OMAStatements.S_mse_1991442
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1991442.main := by
  intro h
  have h0 := congrArg (fun s => (0 : ℕ) ∈ s) (h ∅ ∅ {0})
  simp at h0
