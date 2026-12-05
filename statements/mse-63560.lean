import Mathlib

/-!
# d(4) = 2, d(n+1) = d(n) + n - 1 gives d(n) = n(n-3)/2

The question asks for a closed form of `d(4) = 2`, `d(n+1) = d(n) + n - 1` (the number of diagonals of an `n`-gon). Answer: `d(n) = n(n - 3)/2` for `n ≥ 4`; formalized over `ℚ`.

Source: https://math.stackexchange.com/questions/63560
-/

namespace OMA.S_mse_63560

theorem main : ∀ d : ℕ → ℚ, d 4 = 2 → (∀ n : ℕ, 4 ≤ n → d (n + 1) = d n + (n : ℚ) - 1) → ∀ n : ℕ, 4 ≤ n → d n = (n : ℚ) * ((n : ℚ) - 3) / 2 := by
  sorry

end OMA.S_mse_63560
