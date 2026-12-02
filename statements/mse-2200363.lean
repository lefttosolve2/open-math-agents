import Mathlib

/-!
# Closed form for the sum of (i(i+1))^2

The question asks for a formula for `∑_{i=1}^n (i(i+1))^2`.
Formalized here: `15 · ∑_{i=1}^n (i(i+1))^2 = n(n+1)(n+2)(3n^2+6n+1)`.

Source: https://math.stackexchange.com/questions/2200363
-/

namespace OMA.S_mse_2200363

theorem main : ∀ n : ℕ, 15 * ∑ i ∈ Finset.range n, ((i + 1) * (i + 2)) ^ 2 = n * (n + 1) * (n + 2) * (3 * n ^ 2 + 6 * n + 1) := by
  sorry

end OMA.S_mse_2200363
