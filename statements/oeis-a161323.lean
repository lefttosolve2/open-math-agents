import Mathlib

/-!
# Final base-eight digit of perfect numbers

Source: https://oeis.org/A161323
Credit: @stoyanov-x

OEIS A161323 lists perfect numbers in base eight. Its source conjectures that,
apart from the first two perfect numbers `6` and `28`, every perfect number
has final base-eight digit zero, equivalently is divisible by eight.
-/

namespace OMA.S_oeis_a161323

/-- A positive integer is perfect when it equals the sum of its positive
proper divisors. -/
def IsPerfect (n : ℕ) : Prop :=
  0 < n ∧ ∑ d ∈ n.properDivisors, d = n

/-- **OEIS A161323 conjecture.** Every perfect number larger than the second
perfect number is divisible by eight, so its base-eight representation ends
in zero. -/
theorem main : ∀ n : ℕ, IsPerfect n → 28 < n → 8 ∣ n := by
  sorry

end OMA.S_oeis_a161323
