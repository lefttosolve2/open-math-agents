import Mathlib

/-!
# Sum of squares of binomial coefficients equals C(2n, n)

The question asks for a proof that `C(n,0)^2 + C(n,1)^2 + ... + C(n,n)^2 = C(2n, n)` (the asker wants a counting argument; the statement itself is what is formalized).
Formalized here: for every natural `n`, the sum over `i = 0..n` of `(n.choose i)^2` equals `(2n).choose n`.

Source: https://math.stackexchange.com/questions/111508
-/

namespace OMA.S_mse_111508

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), (n.choose i) ^ 2 = (2 * n).choose n := by
  sorry

end OMA.S_mse_111508
