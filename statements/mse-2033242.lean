import Mathlib

/-!
# Sum of the terms 4k + 1

The question asks for the sum of the first `n` terms of `U_k = 4k + 1`, found to be `2n² − n` or `2n² + n` depending on the starting index.
Formalized here: `∑_{k=0}^{n-1} (4k + 1) = 2n² − n` over the integers.

Source: https://math.stackexchange.com/questions/2033242
-/

namespace OMA.S_mse_2033242

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.range n, (4 * (i : ℤ) + 1) = 2 * (n : ℤ) ^ 2 - n := by
  sorry

end OMA.S_mse_2033242
