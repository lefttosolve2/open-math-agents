import OMAStatements.S_mse_1472820
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1472820.main := by
  intro f a b hab hf
  refine ⟨⟨f b, ?_⟩, ⟨f a, ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hf hx ⟨hab, le_rfl⟩ hx.2
  · rintro _ ⟨x, hx, rfl⟩
    exact hf ⟨le_rfl, hab⟩ hx hx.1
