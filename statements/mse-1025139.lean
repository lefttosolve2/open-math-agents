import Mathlib

/-!
# Sum of binom(m, r) for m = r..n equals binom(n+1, r+1)

The question asks for a proof that `C(r,r) + C(r+1,r) + ... + C(n,r) = C(n+1,r+1)` for positive integers `n ≥ r`.
Formalized here: for natural numbers `r ≤ n` with `0 < r`, `∑ m ∈ Finset.Icc r n, m.choose r = (n + 1).choose (r + 1)`.

Source: https://math.stackexchange.com/questions/1025139
-/

namespace OMA.S_mse_1025139

theorem main : ∀ n r : ℕ, 0 < r → r ≤ n → ∑ m ∈ Finset.Icc r n, Nat.choose m r = Nat.choose (n + 1) (r + 1) := by
  sorry

end OMA.S_mse_1025139
