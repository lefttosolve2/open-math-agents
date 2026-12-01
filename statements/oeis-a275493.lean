import Mathlib

/-!
# A275493: are there infinitely many primitive weird numbers?

Source: https://oeis.org/A275493
Credit: @Maticfu

`n` is *weird* if it is abundant (`σ n > 2 n`) but not semiperfect, that is, `n` is not a sum of
distinct proper divisors of `n`; it is *primitive weird* (a PWN) if in addition no proper divisor of
`n` is weird. The primitive weird numbers are A002975: `70, 836, 4030, 5830, 7192, 7912, 9272, ...`.

The entry records the open problem

  "It is not known unconditionally whether there are infinitely many primitive weird numbers (PWN,
   A002975), although numerical data provides strong evidence: ... Melfi has shown that Cramer's
   conjecture implies the infiniteness of PWN."

and `a(n)` is the number of PWN below `2^n`. `main` states the open problem as a conjecture: for
every `N` there is a primitive weird number at least `N`.

The definitions were checked against the data: the primitive weird numbers below `10000` computed
from them are `70, 836, 4030, 5830, 7192, 7912, 9272`, matching A002975, and there is exactly one
below `2^7 = 128`, as recorded for `a(7)`.
-/

namespace OMA.S_oeis_a275493

/-- `n` is abundant: the sum of its divisors is greater than `2 n`. -/
def IsAbundant (n : ℕ) : Prop := 2 * n < ∑ d ∈ Nat.divisors n, d

/-- `n` is semiperfect: `n` is a sum of distinct proper divisors of `n`. -/
def IsSemiperfect (n : ℕ) : Prop := ∃ s : Finset ℕ, s ⊆ n.properDivisors ∧ s.sum id = n

/-- `n` is weird: abundant but not semiperfect (A006037). -/
def IsWeird (n : ℕ) : Prop := IsAbundant n ∧ ¬ IsSemiperfect n

/-- `n` is a primitive weird number: weird, and no proper divisor of `n` is weird (A002975). -/
def IsPrimitiveWeird (n : ℕ) : Prop := IsWeird n ∧ ∀ d ∈ n.properDivisors, ¬ IsWeird d

/-- A275493, as a conjecture: there are infinitely many primitive weird numbers. -/
theorem main : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ IsPrimitiveWeird n := by
  sorry

end OMA.S_oeis_a275493
