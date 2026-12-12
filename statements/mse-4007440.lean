import Mathlib

/-!
# If aba = b for all a, b in a group G, then G is abelian

The question: `G` is a group with `aba = b` for all `a, b`; prove `G` is abelian. With `b = e`, `a² = e`, so `a⁻¹ = a`, and `ab = (aba)a⁻¹ = ba⁻¹ = ba`.

Source: https://math.stackexchange.com/questions/4007440
-/

namespace OMA.S_mse_4007440

theorem main : ∀ (G : Type) [Group G], (∀ a b : G, a * b * a = b) → ∀ a b : G, a * b = b * a := by
  sorry

end OMA.S_mse_4007440
