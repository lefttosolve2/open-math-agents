import OMAStatements.S_mse_1207953
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1207953.main := by
  intro α A B h x hx
  by_contra hb
  have hmem : x ∈ A ∩ Bᶜ := ⟨hx, hb⟩
  rw [h] at hmem
  exact hmem
