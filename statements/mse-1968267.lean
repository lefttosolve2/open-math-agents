import Mathlib

/-!
# Sum of (k+2)(k+4) closed form

The question asks for an induction proof that `∑_{k=1}^n (k+2)(k+4) = (2n³ + 21n² + 67n)/6`.
Formalized here: for every `n`, that identity holds in `ℚ`.

Source: https://math.stackexchange.com/questions/1968267
-/

namespace OMA.S_mse_1968267

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, ((k : ℚ) + 2) * ((k : ℚ) + 4) = (2 * (n : ℚ) ^ 3 + 21 * (n : ℚ) ^ 2 + 67 * n) / 6 := by
  sorry

end OMA.S_mse_1968267
