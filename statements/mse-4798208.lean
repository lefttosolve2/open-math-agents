import Mathlib

/-!
# (a, c), (b, d) are linearly independent in ℝ² iff ad − bc ≠ 0

The question: prove that in `ℝ²`, `{(a, c), (b, d)}` is linearly independent iff `ad − bc ≠ 0`. The pair is the family `![(a, c), (b, d)]`. If `ad − bc ≠ 0`, `s(a, c) + t(b, d) = 0` gives `s(ad − bc) = 0` and `t(ad − bc) = 0`. If `ad − bc = 0`, the relations `d(a, c) − c(b, d) = 0` and `b(a, c) − a(b, d) = 0` force `a = b = c = d = 0`, and then `1·(a, c) = 0` is a non-trivial relation.

Source: https://math.stackexchange.com/questions/4798208
-/

namespace OMA.S_mse_4798208

theorem main : ∀ a b c d : ℝ, LinearIndependent ℝ ![![a, c], ![b, d]] ↔ a * d - b * c ≠ 0 := by
  sorry

end OMA.S_mse_4798208
