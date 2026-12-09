import Mathlib

/-!
# If ab and ba are invertible, then a and b are invertible

The question: in a ring `A`, show that `ab` and `ba` invertible imply `a` and `b` invertible, and check a proof. Stated for any monoid (a ring under multiplication is one). If `u = ab` and `v = ba` are units, `a` has the right inverse `b u⁻¹` and the left inverse `v⁻¹ b`; a left and a right inverse coincide, so `a` is a unit. Likewise `b` has the right inverse `a v⁻¹` and the left inverse `u⁻¹ a`.

Source: https://math.stackexchange.com/questions/2149371
-/

namespace OMA.S_mse_2149371

theorem main : ∀ (M : Type) [Monoid M] (a b : M), IsUnit (a * b) → IsUnit (b * a) → IsUnit a ∧ IsUnit b := by
  sorry

end OMA.S_mse_2149371
