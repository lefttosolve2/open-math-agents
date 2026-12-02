import Mathlib

/-!
# The sum of the first n cubes

The question asks for an induction proof that `1³ + 2³ + ... + n³ = (n(n+1)/2)²`.
Formalized here: `4 · ∑_{i<n} (i+1)³ = (n(n+1))²`.

Source: https://math.stackexchange.com/questions/1150265
-/

namespace OMA.S_mse_1150265

theorem main : ∀ n : ℕ, 4 * ∑ i ∈ Finset.range n, (i + 1) ^ 3 = (n * (n + 1)) ^ 2 := by
  sorry

end OMA.S_mse_1150265
