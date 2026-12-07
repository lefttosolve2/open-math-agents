import Mathlib

/-!
# If a has odd order and aba⁻¹ = b⁻¹, then b² = e

The question (Gallian, Exercise 4.30): `a`, `b` in a group, `|a|` odd, `aba⁻¹ = b⁻¹`; show `b² = e`. Conjugating twice gives `a²ba⁻² = b`, hence `a^{2m} b a^{−2m} = b`. With `|a| = 2m + 1`, `b = a^{2m+1} b a^{−(2m+1)} = a b a⁻¹ = b⁻¹`.

Source: https://math.stackexchange.com/questions/3073414
-/

namespace OMA.S_mse_3073414

theorem main : ∀ (G : Type*) [Group G] (a b : G), Odd (orderOf a) → a * b * a⁻¹ = b⁻¹ → b ^ 2 = 1 := by
  sorry

end OMA.S_mse_3073414
