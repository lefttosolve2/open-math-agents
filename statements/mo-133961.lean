import Mathlib

namespace OMA.S_mo_133961

/-- Cauchy–Schwarz inequality for positive semidefinite symmetric bilinear forms on a real
vector space: if `B` is symmetric and `B x x ≥ 0` for all `x`, then `(B x y)^2 ≤ B x x * B y y`. -/
theorem main :
    ∀ {V : Type} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V),
      (∀ x y, B x y = B y x) → (∀ x, 0 ≤ B x x) →
      ∀ x y, (B x y) ^ 2 ≤ B x x * B y y := by
  sorry

end OMA.S_mo_133961
