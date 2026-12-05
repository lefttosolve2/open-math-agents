import Mathlib

/-!
# Sum of j(j+1)(j+2)

The question asks: to show by induction `∑_{j=1}^n j(j+1)(j+2) = n(n+1)(n+2)(n+3)/4`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/455197
-/

namespace OMA.S_mse_455197

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.range n, ((k : ℚ) + 1) * ((k : ℚ) + 2) * ((k : ℚ) + 3) = (n : ℚ) * (n + 1) * (n + 2) * (n + 3) / 4 := by
  sorry

end OMA.S_mse_455197
