import Mathlib

/-!
# binom(n,k) = binom(n,n-k)

The question asks for a proof that `C(n,k) = C(n,n-k)`.
Formalized here: for natural numbers `k ≤ n`, `n.choose k = n.choose (n - k)`.

Source: https://math.stackexchange.com/questions/91223
-/

namespace OMA.S_mse_91223

theorem main : ∀ n k : ℕ, k ≤ n → Nat.choose n k = Nat.choose n (n - k) := by
  sorry

end OMA.S_mse_91223
