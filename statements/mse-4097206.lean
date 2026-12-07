import Mathlib

/-!
# If P₁, P₂ and P₁ − P₂ are projections, then the range of P₂ lies in the range of P₁

The question: `P₁`, `P₂` and `P₁ − P₂` are projections; show `R(P₂) ⊆ R(P₁)`. Projections are read as idempotent complex matrices. Expanding `(P₁ − P₂)² = P₁ − P₂` gives `2P₂ = P₁P₂ + P₂P₁`; multiplying by `P₁` on each side gives `P₁P₂ = P₁P₂P₁ = P₂P₁`, so `P₂ = P₁P₂` and `P₂v = P₁(P₂v)`.

Source: https://math.stackexchange.com/questions/4097206
-/

namespace OMA.S_mse_4097206

theorem main : ∀ (n : ℕ) (P₁ P₂ : Matrix (Fin n) (Fin n) ℂ), P₁ * P₁ = P₁ → P₂ * P₂ = P₂ → (P₁ - P₂) * (P₁ - P₂) = P₁ - P₂ → Set.range P₂.mulVec ⊆ Set.range P₁.mulVec := by
  sorry

end OMA.S_mse_4097206
