import Mathlib

/-!
# C(2,2) + C(4,2) + ... + C(2n,2) = n(n+1)(4n-1)/6

The question asks to prove `C(2,2) + C(4,2) + C(6,2) + ... + C(2n,2) = n(n+1)(4n-1)/6` for integers `n ≥ 2`.
Formalized here for natural `n ≥ 2` with `Nat.choose`, the sum cast to `ℚ`.

Source: https://math.stackexchange.com/questions/4773100
-/

namespace OMA.S_mse_4773100

theorem main : ∀ n : ℕ, 2 ≤ n → ∑ k ∈ Finset.Icc 1 n, (((2 * k).choose 2 : ℕ) : ℚ) = (n : ℚ) * (n + 1) * (4 * n - 1) / 6 := by
  sorry

end OMA.S_mse_4773100
