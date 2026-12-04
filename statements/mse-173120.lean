import Mathlib

/-!
# Sum of 2k+1 for k = 1..n is n^2 + 2n

The question asks to prove that for `n ∈ ℕ`, `∑_{k=1}^{n} (2k+1) = n^2 + 2n`.
Formalized here over natural numbers, with the sum over `Finset.Icc 1 n`.

Source: https://math.stackexchange.com/questions/173120
-/

namespace OMA.S_mse_173120

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (2 * k + 1) = n ^ 2 + 2 * n := by
  sorry

end OMA.S_mse_173120
