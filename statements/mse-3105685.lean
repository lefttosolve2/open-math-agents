import Mathlib

/-!
# C(2n, 2) = 2C(n, 2) + n^2

The question asks to show by induction that if `n` is a positive integer, then `C(2n, 2) = 2C(n, 2) + n^2`.
Formalized here for natural `n ≥ 1` with `Nat.choose`.

Source: https://math.stackexchange.com/questions/3105685
-/

namespace OMA.S_mse_3105685

theorem main : ∀ n : ℕ, 1 ≤ n → (2 * n).choose 2 = 2 * n.choose 2 + n ^ 2 := by
  sorry

end OMA.S_mse_3105685
