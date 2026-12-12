import Mathlib

/-!
# Alternating sum of squares

The question asks for an induction proof of `1^2 - 2^2 + 3^2 - ... + (-1)^(n-1) n^2 = (-1)^(n-1) n(n+1)/2`.
Formalized here: for every `n`, twice the sum of the first `n + 1` terms `(-1)^i (i+1)^2` equals
`(-1)^n (n+1)(n+2)`, in the integers.

Source: https://math.stackexchange.com/questions/1433103
-/

namespace OMA.S_mse_1433103

theorem main : ∀ n : ℕ, 2 * ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * ((i : ℤ) + 1) ^ 2 =
    (-1) ^ n * ((n : ℤ) + 1) * ((n : ℤ) + 2) := by
  sorry

end OMA.S_mse_1433103
