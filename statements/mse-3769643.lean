import Mathlib

/-!
# 2⁰ + … + 2^(n−1) divides 2ⁿ + … + 2^(2n−1)

The question asks whether `∑_{i=0}^{n−1} 2^i` divides `∑_{i=n}^{2n−1} 2^i`. It does.
Formalized here for every natural `n`, the second sum taken over `Finset.Ico n (2n)`.

Source: https://math.stackexchange.com/questions/3769643
-/

namespace OMA.S_mse_3769643

theorem main : ∀ n : ℕ, (∑ i ∈ Finset.range n, (2 : ℕ) ^ i) ∣ ∑ i ∈ Finset.Ico n (2 * n), (2 : ℕ) ^ i := by
  sorry

end OMA.S_mse_3769643
