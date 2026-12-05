import Mathlib

/-!
# Three to the n as a binomial sum

The question asks for a proof of the identity 3^n = sum over i from 0 to n of C(n, i) 2^(n-i).
Formalized here: for every natural number n, 3^n equals the sum over i = 0, …, n of `n.choose i * 2 ^ (n - i)`.

Source: https://math.stackexchange.com/questions/388532
-/

namespace OMA.S_mse_388532

theorem main : ∀ n : ℕ, 3 ^ n = ∑ i ∈ Finset.range (n + 1), n.choose i * 2 ^ (n - i) := by
  sorry

end OMA.S_mse_388532
