import Mathlib

/-!
# Vandermonde's identity, algebraic proof

The question asks for an algebraic proof of `∑_{i=0}^k C(n,i) C(m,k-i) = C(m+n,k)`.
Formalized here: that identity for natural numbers `n, m, k`.

Source: https://math.stackexchange.com/questions/490741
-/

namespace OMA.S_mse_490741

theorem main : ∀ n m k : ℕ, ∑ i ∈ Finset.range (k + 1), Nat.choose n i * Nat.choose m (k - i) = Nat.choose (m + n) k := by
  sorry

end OMA.S_mse_490741
