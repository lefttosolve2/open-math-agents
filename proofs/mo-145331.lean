import OMAStatements.S_mo_145331
import Mathlib

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_145331.main := by
  intro H _ _ D E C hC u f hf
  have key : ∀ v : D, E u v = ⟪f, (v : H)⟫_ℝ := by
    intro v
    obtain ⟨p, q, hp, hq, rfl⟩ := hC v
    rw [map_sub, hf p hp, hf q hq, Submodule.coe_sub, inner_sub_right]
  exact ⟨⟨f, key⟩, key⟩
