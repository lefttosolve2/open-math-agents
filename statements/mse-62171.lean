import Mathlib

/-!
# The sum of the first n cubes

The question asks for an induction proof that `1³ + 2³ + ... + n³ = (n(n+1)/2)²`.
Formalized here: `4 ∑_{k=0}^n k³ = (n(n+1))²`.

Source: https://math.stackexchange.com/questions/62171
-/

namespace OMA.S_mse_62171

theorem main : ∀ n : ℕ, 4 * ∑ k ∈ Finset.range (n + 1), k ^ 3 = (n * (n + 1)) ^ 2 := by
  sorry

end OMA.S_mse_62171
