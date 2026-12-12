import Mathlib

/-!
# C(2n,n) + C(2n,n-1) = (1/2) C(2n+2,n+1)

The question asks for a proof of `C(2n,n) + C(2n,n-1) = ½ C(2n+2,n+1)`.
Formalized here: for `n ≥ 1`, `2 * (C(2n,n) + C(2n,n-1)) = C(2n+2,n+1)`.

Source: https://math.stackexchange.com/questions/1434556
-/

namespace OMA.S_mse_1434556

theorem main : ∀ n : ℕ, 1 ≤ n → 2 * ((2 * n).choose n + (2 * n).choose (n - 1)) = (2 * n + 2).choose (n + 1) := by
  sorry

end OMA.S_mse_1434556
