import Mathlib

/-!
# (x + y + z)³ + 9xyz ≥ 4(x + y + z)(xy + yz + zx) for x, y, z ≥ 0

The question asks to prove `(x + y + z)³ + 9xyz ≥ 4(x + y + z)(xy + yz + zx)` where `x, y, z ≥ 0`.
Formalized here for nonnegative reals.

Source: https://math.stackexchange.com/questions/3254924
-/

namespace OMA.S_mse_3254924

theorem main : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → (x + y + z) ^ 3 + 9 * x * y * z ≥ 4 * (x + y + z) * (x * y + y * z + z * x) := by
  sorry

end OMA.S_mse_3254924
