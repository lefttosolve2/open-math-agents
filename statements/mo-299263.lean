import Mathlib

/-! Source: https://mathoverflow.net/questions/299263 -/

namespace OMA.S_mo_299263

open scoped InnerProductSpace

/-- The sum of two closed Hilbert subspaces is closed exactly when projection away from the first is bounded below on the second modulo their intersection. -/
theorem main : ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A B : Submodule ℂ E), IsClosed (A : Set E) → IsClosed (B : Set E) →
    (IsClosed ((A ⊔ B : Submodule ℂ E) : Set E) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ v ∈ B, v ∈ (A ⊓ B)ᗮ →
        ‖v‖ ≤ c * ‖Aᗮ.starProjection v‖) := by sorry

end OMA.S_mo_299263
