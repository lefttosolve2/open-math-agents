import Mathlib

/-!
# A236509: Primes p with p + 2, p + 6 and prime(p) + 6 all prime.

Source: https://oeis.org/A236509
Credit: @chmillera-hub

The entry records that, according to the conjecture in A236508, this sequence should have
infinitely many terms.

Here `prime(p)` is the `p`-th prime with `prime(1) = 2`, which is `Nat.nth Nat.Prime (p - 1)`
because `Nat.nth` counts from zero. The first term is `5`, since `7`, `11` and
`prime(5) + 6 = 17` are all prime.
-/

namespace OMA.S_oeis_a236509

/-- There are infinitely many primes `p` such that `p + 2`, `p + 6` and `prime(p) + 6` are all
prime, where `prime(p)` is the `p`-th prime. -/
theorem main : {p : ℕ | p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime ∧
    (Nat.nth Nat.Prime (p - 1) + 6).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a236509
