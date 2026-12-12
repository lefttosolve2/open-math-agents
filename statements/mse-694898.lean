import Mathlib

/-!
# The sum of 2^(4i) for i < 5x is divisible by 11

The question asks to show `∑_{i=0}^{5x-1} 2^{4i} ≡ 0 (mod 11)`.
Formalized here over the naturals as divisibility by `11` for every `x`.

Source: https://math.stackexchange.com/questions/694898
-/

namespace OMA.S_mse_694898

theorem main : ∀ x : ℕ, 11 ∣ ∑ i ∈ Finset.range (5 * x), 2 ^ (4 * i) := by
  sorry

end OMA.S_mse_694898
