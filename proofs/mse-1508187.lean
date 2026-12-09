import OMAStatements.S_mse_1508187
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1508187.main := by
  intro α β f
  constructor
  · intro hf A B
    exact Set.image_inter hf
  · intro h x y hxy
    have h1 : f x ∈ f '' ({x} ∩ {y}) := by
      rw [h]
      exact ⟨⟨x, rfl, rfl⟩, ⟨y, rfl, hxy.symm⟩⟩
    obtain ⟨z, ⟨hz1, hz2⟩, _⟩ := h1
    exact hz1.symm.trans hz2
