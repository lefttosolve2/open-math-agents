import Mathlib

/-!
# Sum of 3/4^i is less than 1

The question asks for an induction proof that `Σ_{i=1}^{n} 3/4^i < 1`.
Formalized here: for every natural `n`, via the closed form `1 - 1/4^n`.

Source: https://math.stackexchange.com/questions/340087
-/

namespace OMA.S_mse_340087

theorem main : ∀ n : ℕ, Finset.sum (Finset.range n) (fun i : ℕ => (3 : ℝ) / 4 ^ (i + 1)) < 1 := by
  sorry

end OMA.S_mse_340087
