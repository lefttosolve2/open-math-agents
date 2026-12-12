import OMAStatements.S_mse_603768
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_603768.main := by
  intro h
  have h0 : (0 : ℕ) ∈ (fun _ : ℕ => (0 : ℕ)) '' ({0} : Set ℕ) ∩ (fun _ : ℕ => (0 : ℕ)) '' ({1} : Set ℕ) := ⟨⟨0, rfl, rfl⟩, ⟨1, rfl, rfl⟩⟩
  obtain ⟨x, hx, _⟩ := h (fun _ : ℕ => (0 : ℕ)) {0} {1} h0
  simp at hx
