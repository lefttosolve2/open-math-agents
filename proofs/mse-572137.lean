import OMAStatements.S_mse_572137
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_572137.main := by
  intro G H _ _ ψ hs h₁ h₂
  obtain ⟨a, ha⟩ := hs h₁
  obtain ⟨b, hb⟩ := hs h₂
  refine Nat.card_congr ⟨fun g => ⟨g.1 * a⁻¹ * b, ?_⟩, fun g => ⟨g.1 * b⁻¹ * a, ?_⟩, ?_, ?_⟩
  · simp [map_mul, map_inv, g.2, ha, hb]
  · simp [map_mul, map_inv, g.2, ha, hb]
  · intro g
    apply Subtype.ext
    show g.1 * a⁻¹ * b * b⁻¹ * a = g.1
    group
  · intro g
    apply Subtype.ext
    show g.1 * b⁻¹ * a * a⁻¹ * b = g.1
    group
