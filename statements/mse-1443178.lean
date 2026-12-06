import Mathlib

/-!
# If a is the only element of order 2 in G, then a is central

The question: prove `o(a) = o(gag⁻¹)`, and deduce that if `a` is the only element of order `2` in `G` then `a` commutes with every element of `G`. Stated as the deduction, for any group `G`. Conjugation by `g` is an automorphism, so `gag⁻¹` has order `2`, hence `gag⁻¹ = a`, i.e. `ga = ag`.

Source: https://math.stackexchange.com/questions/1443178
-/

namespace OMA.S_mse_1443178

theorem main : ∀ (G : Type) [Group G] (a : G), orderOf a = 2 → (∀ b : G, orderOf b = 2 → b = a) → ∀ g : G, g * a = a * g := by
  sorry

end OMA.S_mse_1443178
