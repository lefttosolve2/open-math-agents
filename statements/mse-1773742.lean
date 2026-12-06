import Mathlib

/-!
# C(n, k) + 2 C(n, k+1) + C(n, k+2) = C(n+2, k+2)

The question: using the binomial identity (Pascal’s rule), prove `C(n, k) + 2C(n, k + 1) + C(n, k + 2) = C(n + 2, k + 2)`. Pascal’s rule gives `C(n + 2, k + 2) = C(n + 1, k + 1) + C(n + 1, k + 2)`, and each of these splits once more.

Source: https://math.stackexchange.com/questions/1773742
-/

namespace OMA.S_mse_1773742

theorem main : ∀ n k : ℕ, Nat.choose n k + 2 * Nat.choose n (k + 1) + Nat.choose n (k + 2) = Nat.choose (n + 2) (k + 2) := by
  sorry

end OMA.S_mse_1773742
