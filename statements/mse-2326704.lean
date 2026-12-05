import Mathlib

/-!
# If 25 ∣ a⁵ + b⁵ + c⁵ + d⁵ + e⁵ then 5 ∣ abcde

The question asks: let `a, b, c, d, e ∈ ℕ` with `25 ∣ a⁵ + b⁵ + c⁵ + d⁵ + e⁵`; prove that `5 ∣ abcde`.

Source: https://math.stackexchange.com/questions/2326704
-/

namespace OMA.S_mse_2326704

theorem main : ∀ a b c d e : ℕ, 25 ∣ a ^ 5 + b ^ 5 + c ^ 5 + d ^ 5 + e ^ 5 → 5 ∣ a * b * c * d * e := by
  sorry

end OMA.S_mse_2326704
