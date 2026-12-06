import Mathlib

/-!
# If ab = ba⁻¹ and ba = ab⁻¹ in a group, then a⁴ = b⁴ = e

The question: if `a, b` are group elements with `ab = ba⁻¹` and `ba = ab⁻¹`, show `a⁴ = b⁴ = e`. First `ab·ba = ba⁻¹·ab⁻¹ = e`, so `a²b² = e`. From `ab = ba⁻¹`, `ba = a⁻¹b`; with `ba = ab⁻¹` this gives `a⁻¹b = ab⁻¹`, so `a² = b²`. Then `a⁴ = a²b² = e` and `b⁴ = a²b² = e`.

Source: https://math.stackexchange.com/questions/2222709
-/

namespace OMA.S_mse_2222709

theorem main : ∀ (G : Type) [Group G] (a b : G), a * b = b * a⁻¹ → b * a = a * b⁻¹ → a ^ 4 = 1 ∧ b ^ 4 = 1 := by
  sorry

end OMA.S_mse_2222709
