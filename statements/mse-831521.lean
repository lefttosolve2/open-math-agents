import Mathlib

/-!
# (n+1)^2 + (n+2)^2 + ... + (2n)^2 = n(2n+1)(7n+1)/6

The question asks to prove that `(n+1)^2 + (n+2)^2 + ... + (2n)^2 = n(2n+1)(7n+1)/6`.
Formalized here for every natural `n`, as a sum over `Finset.Icc (n+1) (2n)` with rational values.

Source: https://math.stackexchange.com/questions/831521
-/

namespace OMA.S_mse_831521

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.Icc (n + 1) (2 * n), (i : ℚ) ^ 2 = (n : ℚ) * (2 * n + 1) * (7 * n + 1) / 6 := by
  sorry

end OMA.S_mse_831521
