import Mathlib

/-!
# The hockey-stick identity

The question asks for the sum `C(n,n) + C(n+1,n) + ... + C(n+m,n)` of a row of Pascal's triangle.
Formalized here: `∑_{k=0}^{m} C(n+k, n) = C(n+m+1, n+1)`.

Source: https://math.stackexchange.com/questions/1172721
-/

namespace OMA.S_mse_1172721

theorem main : ∀ n m : ℕ, ∑ k ∈ Finset.range (m + 1), Nat.choose (n + k) n = Nat.choose (n + m + 1) (n + 1) := by
  sorry

end OMA.S_mse_1172721
