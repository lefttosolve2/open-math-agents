import Mathlib

/-!
# sum_(k=0)^n C(3n-k, 2n) = C(3n+1, n)

The question asks to prove `∑_{k=0}^{n} C(3n-k, 2n) = C(3n+1, n)`.
Formalized here for every natural `n`.

Source: https://math.stackexchange.com/questions/1862918
-/

namespace OMA.S_mse_1862918

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (3 * n - k).choose (2 * n) = (3 * n + 1).choose n := by
  sorry

end OMA.S_mse_1862918
