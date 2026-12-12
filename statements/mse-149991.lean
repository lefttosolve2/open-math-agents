import Mathlib

/-!
# The sum of i(i+1)(i+2) is n(n+1)(n+2)(n+3)/4

The question asks for an induction proof that `∑_{i=0}^n i(i+1)(i+2) = n(n+1)(n+2)(n+3)/4`.
Formalized here: `4 ∑_{i=0}^n i(i+1)(i+2) = n(n+1)(n+2)(n+3)`.

Source: https://math.stackexchange.com/questions/149991
-/

namespace OMA.S_mse_149991

theorem main : ∀ n : ℕ, 4 * ∑ i ∈ Finset.range (n + 1), i * (i + 1) * (i + 2) = n * (n + 1) * (n + 2) * (n + 3) := by
  sorry

end OMA.S_mse_149991
