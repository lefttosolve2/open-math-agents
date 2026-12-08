import Mathlib

/-!
# A275492: Number of primitive weird numbers (A002975) between 10^n and 10^(n+1).

Source: https://oeis.org/A275492
Credit: @moopmopper

Comment in the entry: It is not known unconditionally whether there are infinitely many
primitive weird numbers (PWN, A002975), although numerical data provides strong evidence [...]
Melfi has shown that Cramer's conjecture implies the infiniteness of PWN.

Conventions:
* A number `n` is weird if it is abundant, `σ(n) > 2n`, and not semiperfect: no set of distinct
  proper divisors of `n` sums to `n` (A006037). It is primitive weird if moreover no proper
  divisor of `n` is weird (A002975: weird numbers with no proper weird divisors).
* The open question in the comment is whether there are infinitely many primitive weird
  numbers; `main` states that there are. Equivalently, `a n > 0` for infinitely many `n`, where
  `a n` (defined below, the sequence itself) counts the primitive weird numbers `m` with
  `10^n < m < 10^(n+1)`: each such range is finite, and the ranges cover every `m > 1` that is not
  a power of `10`, while no power of `10` is weird (`10^0 = 1` and `10` are deficient, and
  `10^k` for `k ≥ 2` is a multiple of the semiperfect number `20`).
* Sanity check: a direct computation with these definitions gives exactly the primitive weird
  numbers `70, 836, 4030, 5830, 7192, 7912, 9272, 10792, 17272, 45356, 73616, 83312, 91388`
  below `10^5`, i.e. the terms of A002975 there, and hence `a 0, ..., a 4 = 0, 1, 1, 5, 6`, the
  entry's first terms.
-/

namespace OMA.S_oeis_a275492

/-- `n` is weird: abundant (`σ(n) > 2n`) but not a sum of distinct proper divisors of `n`. -/
def Weird (n : ℕ) : Prop :=
  2 * n < ∑ d ∈ n.divisors, d ∧ ¬ ∃ s ⊆ n.properDivisors, ∑ d ∈ s, d = n

/-- `n` is a primitive weird number: weird, with no weird proper divisor. -/
def PrimitiveWeird (n : ℕ) : Prop :=
  Weird n ∧ ∀ d ∈ n.properDivisors, ¬ Weird d

/-- A275492(n): the number of primitive weird numbers strictly between `10^n` and `10^(n+1)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {m : ℕ | 10 ^ n < m ∧ m < 10 ^ (n + 1) ∧ PrimitiveWeird m}

/-- There are infinitely many primitive weird numbers. -/
theorem main : {n : ℕ | PrimitiveWeird n}.Infinite := by
  sorry

end OMA.S_oeis_a275492
