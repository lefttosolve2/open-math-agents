import OMAStatements.S_mse_1954820
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1954820.main := by
  intro h
  have hs := h (fun a b => b = 2 ∧ (a = 1 ∨ a = 2))
    (by intro a b c h1 h2; exact ⟨h2.1, h1.2⟩)
    (fun a b c h1 h2 => ⟨h2.1, Or.inr h1.1⟩)
  have h12 : (fun a b : ℕ => b = 2 ∧ (a = 1 ∨ a = 2)) 1 2 := ⟨rfl, Or.inl rfl⟩
  have h21 := hs h12
  exact absurd h21.1 (by norm_num)
