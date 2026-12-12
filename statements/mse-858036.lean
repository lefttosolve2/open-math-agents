import Mathlib

/-!
# Sum of k(k+1)(k+2) by induction

The question asks for an induction proof of `1·2·3 + 2·3·4 + ... + k(k+1)(k+2) = k(k+1)(k+2)(k+3)/4`.
Formalized here: for every `n`, four times the sum of `i(i+1)(i+2)` over `i = 0..n` equals
`n(n+1)(n+2)(n+3)`.

Source: https://math.stackexchange.com/questions/858036
-/

namespace OMA.S_mse_858036

theorem main : ∀ n : ℕ, 4 * ∑ i ∈ Finset.range (n + 1), i * (i + 1) * (i + 2) = n * (n + 1) * (n + 2) * (n + 3) := by
  sorry

end OMA.S_mse_858036
