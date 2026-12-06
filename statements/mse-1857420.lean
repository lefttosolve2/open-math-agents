import Mathlib

/-!
# ⋂ᵢ (−∞, y + 1/i] = (−∞, y]

The question: with `Aᵢ = (−∞, y + 1/i]`, show `⋂_{i=1}^∞ Aᵢ = (−∞, y]`. Indexed as `i + 1` over `i ∈ ℕ`, so that it runs over the positive integers. `(−∞, y]` lies in every `Aᵢ`; if `x > y`, some `1/(i + 1) < x − y` and `x ∉ Aᵢ`.

Source: https://math.stackexchange.com/questions/1857420
-/

namespace OMA.S_mse_1857420

theorem main : ∀ y : ℝ, (⋂ i : ℕ, Set.Iic (y + 1 / ((i : ℝ) + 1))) = Set.Iic y := by
  sorry

end OMA.S_mse_1857420
