import Mathlib

/-!
# Sum of the first n triangular numbers is n(n+1)(n+2)/6

The question asks to prove `(1) + (1+2) + ⋯ + (1+2+⋯+n) = n(n+1)(n+2)/6` for all positive integers `n`.
Formalized here over `ℚ` for every natural `n`.

Source: https://math.stackexchange.com/questions/376284
-/

namespace OMA.S_mse_376284

theorem main : ∀ n : ℕ, (∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 k, (j : ℚ)) = n * (n + 1) * (n + 2) / 6 := by
  sorry

end OMA.S_mse_376284
