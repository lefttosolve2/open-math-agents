import Mathlib

/-!
# sum_(k=0)^m (-1)^k C(n,k) C(n-k,m-k) = 0

The question asks to prove `∑_{k=0}^{m} (-1)^k C(n,k) C(n-k, m-k) = 0`.
Formalized here for natural `n` and `m ≥ 1` (at `m = 0` the sum is `1`), evaluated in the integers.

Source: https://math.stackexchange.com/questions/1035983
-/

namespace OMA.S_mse_1035983

theorem main : ∀ n m : ℕ, 1 ≤ m → ∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * ((n.choose k : ℤ) * ((n - k).choose (m - k) : ℤ)) = 0 := by
  sorry

end OMA.S_mse_1035983
