import Mathlib

/-!
# Closed form of the sum of the first n cubes

The question asks for a closed form of `∑_{i=1}^n i³`.
Formalized here: for every `n`, `∑_{i=0}^{n} i³ = (n(n+1)/2)²` in `ℚ`.

Source: https://math.stackexchange.com/questions/506784
-/

namespace OMA.S_mse_506784

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), (i : ℚ) ^ 3 = ((n : ℚ) * (n + 1) / 2) ^ 2 := by
  sorry

end OMA.S_mse_506784
