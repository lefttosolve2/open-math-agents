import Mathlib

/-!
# A275492: Number of primitive weird numbers (A002975) between 10^n and 10^(n+1)

Source: https://oeis.org/A275492
Credit: @Chenhao-Tang

The entry records that it is not known unconditionally whether there are infinitely many
primitive weird numbers (OEIS A002975): the counts in this sequence grow rapidly, and Melfi
has shown that Cramer's conjecture implies their infiniteness. We state the conjectured
answer, namely that there are infinitely many primitive weird numbers.

Conventions: Mathlib's `Nat.Weird n` means that `n` is abundant (the sum of its proper
divisors exceeds `n`) and not pseudoperfect (`n` is not a sum of distinct proper divisors),
which is OEIS A006037. A weird number is *primitive* (OEIS A002975) when none of its proper
divisors is weird.
-/

namespace OMA.S_oeis_a275492

/-- A primitive weird number (OEIS A002975): a weird number with no proper weird divisor. -/
def IsPrimitiveWeird (n : ℕ) : Prop :=
  Nat.Weird n ∧ ∀ d ∈ n.properDivisors, ¬ Nat.Weird d

/-- There are infinitely many primitive weird numbers. -/
theorem main : {n : ℕ | IsPrimitiveWeird n}.Infinite := by
  sorry

end OMA.S_oeis_a275492
