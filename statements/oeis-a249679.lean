import Mathlib

/-!
# Terms of the prime-prefix sums divisible by three

Source: https://oeis.org/A249679
Credit: @stoyanov-x

OEIS A007504 lists the prefix sums of the primes:
`0, 2, 5, 10, 17, 28, ...`, with offset zero. This file filters those values by
divisibility by three to define OEIS A249679 and states the asymptotic
conjecture recorded there.
-/

open Asymptotics Filter
open scoped Topology

namespace OMA.S_oeis_a249679

/-- Sum of the first `n` primes. The case `n = 0` is zero, matching the
offset-zero convention of OEIS A007504. -/
noncomputable def primePrefixSum (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, Nat.nth Nat.Prime k

/-- The `n`-th natural number that is a prefix sum of primes and is divisible
by three. This is OEIS A249679. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth (fun m => ∃ k : ℕ, m = primePrefixSum k ∧ 3 ∣ m) n

/-- **OEIS A249679 conjecture.** The filtered prefix sums of the primes satisfy
`a(n) ~ 9 n^2 log(n) / 2`. -/
theorem main :
    (fun n : ℕ => (a n : ℝ)) ~[atTop]
      (fun n : ℕ => (9 / 2 : ℝ) * (n : ℝ) ^ 2 * Real.log n) := by
  sorry

end OMA.S_oeis_a249679
