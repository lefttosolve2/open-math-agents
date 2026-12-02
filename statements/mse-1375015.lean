import Mathlib

/-!
# Sum of 1/(i(i+1)(i+2)) by induction

The question asks for an induction proof that `1/(1·2·3) + ⋯ + 1/(n(n+1)(n+2)) = n(n+3)/(4(n+1)(n+2))`.
Formalized here: for every `n ≥ 1`, `∑_{i=1}^n 1/(i(i+1)(i+2)) = n(n+3)/(4(n+1)(n+2))` in `ℚ`.

Source: https://math.stackexchange.com/questions/1375015
-/

namespace OMA.S_mse_1375015

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ i ∈ Finset.Icc 1 n, (1 : ℚ) / (i * (i + 1) * (i + 2)) = n * (n + 3) / (4 * (n + 1) * (n + 2)) := by
  sorry

end OMA.S_mse_1375015
