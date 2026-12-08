import Mathlib

/-!
# If z² + z + 1 = 0 then z⁴ + 1/z⁴ = −1

The question: given a complex `z` with `z² + z + 1 = 0`, compute `z⁴ + 1/z⁴` without finding the roots. Stated: `z⁴ + 1/z⁴ = −1`. Multiplying by `z − 1` gives `z³ = 1`, so `z⁴ = z` and `1/z⁴ = 1/z = z²`, and the sum is `z + z² = −1`.

Source: https://math.stackexchange.com/questions/95562
-/

namespace OMA.S_mse_95562

theorem main : ∀ z : ℂ, z ^ 2 + z + 1 = 0 → z ^ 4 + 1 / z ^ 4 = -1 := by
  sorry

end OMA.S_mse_95562
