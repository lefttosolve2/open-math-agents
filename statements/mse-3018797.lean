import Mathlib

/-!
# k^2 + 1 divides k^5 + 3 exactly for k = -3, -1, 0, 1, 2

The question asks for all `k` such that `k⁵ + 3` is divisible by `k² + 1`.
Formalized here over the integers: `k² + 1 ∣ k⁵ + 3` if and only if `k ∈ {−3, −1, 0, 1, 2}`.

Source: https://math.stackexchange.com/questions/3018797
-/

namespace OMA.S_mse_3018797

theorem main : ∀ k : ℤ, k ^ 2 + 1 ∣ k ^ 5 + 3 ↔ k = -3 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by
  sorry

end OMA.S_mse_3018797
