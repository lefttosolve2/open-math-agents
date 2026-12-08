import Mathlib

/-!
# In a ring, an element with exactly one right inverse is a unit

The question: for an element `u` of a ring that has a right inverse, why does "`u` is not a unit" imply that `u` has at least two right inverses? Stated in the contrapositive form: if `u` has a unique right inverse, then `u` is a unit. With `uv = 1`, the element `vu − 1 + v` is also a right inverse of `u`, so by uniqueness it equals `v`, which gives `vu = 1`.

Source: https://math.stackexchange.com/questions/155966
-/

namespace OMA.S_mse_155966

theorem main : ∀ (R : Type) [Ring R] (u : R), (∃! v : R, u * v = 1) → IsUnit u := by
  sorry

end OMA.S_mse_155966
