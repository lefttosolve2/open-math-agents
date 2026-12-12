import OMAStatements.S_mse_1382863
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1382863.main := by
  intro α A B h x hxB hxA
  have h2 : x ∈ A ∩ B := ⟨hxA, hxB⟩
  rw [h] at h2
  exact h2
