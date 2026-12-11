import Mathlib

/-!
# Σ_{i=1}^n (3i - 2) = n(3n - 1)/2

The question asks to prove by induction that `Σ_{i=1}^n (3i - 2) = (n/2)(3n - 1)` for every natural `n`. Formalized over `ℚ`.

Source: https://math.stackexchange.com/questions/844975
-/

namespace OMA.S_mse_844975

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, (3 * (i : ℚ) - 2) = (n : ℚ) / 2 * (3 * (n : ℚ) - 1) := by
  sorry

end OMA.S_mse_844975
