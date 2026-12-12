import Mathlib

/-!
# The unit sphere in R^m is compact

The question asks to show that `X = {x ∈ R^m : |x| = 1}` is compact.
Formalized here: in Euclidean space `ℝ^m`, the set of vectors of norm `1` is compact.

Source: https://math.stackexchange.com/questions/310528
-/

namespace OMA.S_mse_310528

theorem main : ∀ m : ℕ, IsCompact {x : EuclideanSpace ℝ (Fin m) | ‖x‖ = 1} := by
  sorry

end OMA.S_mse_310528
