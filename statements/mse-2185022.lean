import Mathlib

/-!
# The set of natural numbers is closed in R

The question asks for a proof that `N` is a closed subset of `(R, |x - y|)`.
Formalized here: the range of the cast `ℕ → ℝ` is closed.

Source: https://math.stackexchange.com/questions/2185022
-/

namespace OMA.S_mse_2185022

theorem main : IsClosed (Set.range (Nat.cast : ℕ → ℝ)) := by
  sorry

end OMA.S_mse_2185022
