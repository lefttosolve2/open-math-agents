import Mathlib

/-!
# 3^n = Σ C(n,i) 2^(n-i)

The question asks for a combinatorial proof of `3^n = Σ_{i=0}^{n} C(n,i) 2^(n-i)`.
Formalized here: for every natural number `n`, `3 ^ n = ∑ i ∈ range (n + 1), n.choose i * 2 ^ (n - i)`.

Source: https://math.stackexchange.com/questions/388532
-/

namespace OMA.S_mse_388532

theorem main : ∀ n : ℕ, 3 ^ n = ∑ i ∈ Finset.range (n + 1), n.choose i * 2 ^ (n - i) := by
  sorry

end OMA.S_mse_388532
