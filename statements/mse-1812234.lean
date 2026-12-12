import Mathlib

/-!
# The sum of the first n odd integers

The question asks for a proof that the sum of the first `n` odd integers is `n^2`.
Formalized here: `∑_{i<n} (2i + 1) = n^2`.

Source: https://math.stackexchange.com/questions/1812234
-/

namespace OMA.S_mse_1812234

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  sorry

end OMA.S_mse_1812234
