import Mathlib

/-!
# (ℚ, +) is not isomorphic to (ℚ*, ×)

The question: prove the additive group `ℚ` is not isomorphic to the multiplicative group `ℚ*`. Stated with `Multiplicative ℚ` for `(ℚ, +)` and the unit group `ℚˣ` for `(ℚ*, ×)`. Every element of `ℚ` is twice another, so under an isomorphism `2 ∈ ℚ*` would be a square `v²` with `v ∈ ℚ*`; but `√2` is irrational.

Source: https://math.stackexchange.com/questions/1514269
-/

namespace OMA.S_mse_1514269

theorem main : ¬ Nonempty (Multiplicative ℚ ≃* ℚˣ) := by
  sorry

end OMA.S_mse_1514269
