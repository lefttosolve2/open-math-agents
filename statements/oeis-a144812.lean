import Mathlib

/-!
# A144812: Integers having ideal digital mean up to base 7.

Source: https://oeis.org/A144812
Credit: @gaudinfrederic

The digital mean condition is `dm(b, n) = (Sum 2*d_i - (b-1)) / (2*d) = 0`,
equivalently `2 * (sum of base-b digits) = (b - 1) * (number of base-b digits)`.

OEIS comment: "There are no integers less than 2^32 for which this is true to
base 8. It is believed there are either infinitely many starting at some larger
n, or none." This file states the existence half of that conjecture: some
integer greater than `2^32` has ideal digital mean in every base `2 <= b <= 8`.
-/

namespace OMA.S_oeis_a144812

/-- `n` has ideal digital mean in base `b`: twice the sum of its base-`b` digits
equals `b - 1` times the number of base-`b` digits (mean digit exactly `(b-1)/2`). -/
def IdealDigitalMean (b n : ℕ) : Prop :=
  2 * (Nat.digits b n).sum = (b - 1) * (Nat.digits b n).length

/-- Existence half of the A144812 conjecture: an integer above `2^32` with ideal
digital mean simultaneously in all bases `2 <= b <= 8`. -/
theorem main : ∃ n : ℕ, 2 ^ 32 < n ∧
    ∀ b : ℕ, 2 ≤ b → b ≤ 8 → IdealDigitalMean b n := by
  sorry

end OMA.S_oeis_a144812
