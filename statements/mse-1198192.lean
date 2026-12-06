import Mathlib

/-!
# (ℚ, +) and (ℝ, +) are not isomorphic

The question: prove that the groups `(ℚ, +)` and `(ℝ, +)` are not isomorphic. An isomorphism is a bijection, so `ℝ` would inject into the countable set `ℚ` and be countable, but `ℝ` is uncountable.

Source: https://math.stackexchange.com/questions/1198192
-/

namespace OMA.S_mse_1198192

theorem main : ¬ Nonempty (ℚ ≃+ ℝ) := by
  sorry

end OMA.S_mse_1198192
