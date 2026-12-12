import Mathlib

/-!
# The sum of the first cubes

The question asks about a pictorial derivation of the sum of cubes `1^3 + ... + n^3 = (n(n+1)/2)^2`.
Formalized here: for every `n`, four times the sum of `i^3` over `i = 0..n` equals `n^2 (n+1)^2`.

Source: https://math.stackexchange.com/questions/928872
-/

namespace OMA.S_mse_928872

theorem main : ∀ n : ℕ, 4 * ∑ i ∈ Finset.range (n + 1), i ^ 3 = n ^ 2 * (n + 1) ^ 2 := by
  sorry

end OMA.S_mse_928872
