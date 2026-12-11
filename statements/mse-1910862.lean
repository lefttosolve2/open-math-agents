import Mathlib

/-!
# Sum of 1/(i(i+1)) from 2 to n+1

The question asks for an induction proof that `∑_{i=2}^{n+1} 1/(i(i+1)) = n/(2(n+2))`.
Formalized here: for every `n`, `∑_{i=2}^{n+1} 1/(i(i+1)) = n/(2(n+2))` in `ℚ`.

Source: https://math.stackexchange.com/questions/1910862
-/

namespace OMA.S_mse_1910862

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.Icc 2 (n + 1), (1 : ℚ) / (i * (i + 1)) = n / (2 * (n + 2)) := by
  sorry

end OMA.S_mse_1910862
