import Mathlib

/-!
# If ab = ba, then (ab)^(|a||b|) = e

The question: if `a, b ∈ G` and `ab = ba`, prove `(ab)^(|a||b|) = e`. Here `|a|` is `orderOf a` (which is `0` for an element of infinite order, making the claim trivial). Since `a` and `b` commute, `(ab)^(|a||b|) = (a^|a|)^|b| (b^|b|)^|a| = e`.

Source: https://math.stackexchange.com/questions/655010
-/

namespace OMA.S_mse_655010

theorem main : ∀ (G : Type*) [Group G] (a b : G), a * b = b * a → (a * b) ^ (orderOf a * orderOf b) = 1 := by
  sorry

end OMA.S_mse_655010
