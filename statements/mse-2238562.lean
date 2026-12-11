import Mathlib

/-!
# abc, bca and cab have the same order in any group

The question: in a group `G`, for all `a, b, c`, the elements `abc`, `bca`, `cab` have the same order. In general `yx = x⁻¹(xy)x`, a conjugate of `xy`, and conjugation is an automorphism, so `ord(xy) = ord(yx)`. Apply it with `x = a, y = bc` and with `x = b, y = ca`.

Source: https://math.stackexchange.com/questions/2238562
-/

namespace OMA.S_mse_2238562

theorem main : ∀ (G : Type) [Group G] (a b c : G), orderOf (a * b * c) = orderOf (b * c * a) ∧ orderOf (b * c * a) = orderOf (c * a * b) := by
  sorry

end OMA.S_mse_2238562
