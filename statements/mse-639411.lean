import Mathlib

/-!
# A double sum of i*j factors as a product of sums

The question asks whether `∑_{i=1}^{n} ∑_{j=1}^{m} i j = (∑ i)(∑ j)` is immediate.
Formalized here: the identity for natural numbers `n, m`.

Source: https://math.stackexchange.com/questions/639411
-/

namespace OMA.S_mse_639411

theorem main : ∀ n m : ℕ, ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m, i * j = (∑ i ∈ Finset.Icc 1 n, i) * ∑ j ∈ Finset.Icc 1 m, j := by
  sorry

end OMA.S_mse_639411
