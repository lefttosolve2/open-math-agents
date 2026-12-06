import OMAStatements.S_oeis_a210465

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a210465.R1: Shevelev-Moses split into the gap dichotomy, the two infinite cases and the twin prime link

A210465: `a(n)` is the least `good` prime `p` whose interval `(p * n, nextGood p * n)` contains exactly
one `good` number, where `good p` means `p` is prime and `p % 3 = 1`. Shevelev and Moses conjecture: (1) if `q` is the least prime above
`a(n)`, then `q - a(n)` is `4` or `6`, and both cases occur infinitely often; (2) if `q - a(n) = 4`
then `q` is the lesser member of a twin prime pair. The target lists these as four conjuncts.

The four pieces are independent:

* `H1` (gap dichotomy): for every `n ≥ 2`, `nextPrime (a n) - a n` is `4` or `6`. This bounds the
  first prime gap above a specific sequence; it says nothing about how often each value occurs.
* `H2` (gap 4 infinitely often): the set of `n` with gap `4` is infinite.
* `H3` (gap 6 infinitely often): the set of `n` with gap `6` is infinite; a separate infinitude
  statement, and neither of `H2`, `H3` implies the other.
* `H4` (twin prime link): if the gap is `4` then `nextPrime (a n) + 2` is prime, i.e. the upper end
  starts a twin pair. This is a statement about the arithmetic of those primes, not about counting.

`main` repacks the four conjuncts of the target.
-/

namespace OMA.R_oeis_a210465_R1

open OMA.S_oeis_a210465

/-- The first prime above a n is 4 or 6 away: the gap dichotomy. -/
def H1 : Prop :=
  (∀ n : ℕ, 2 ≤ n → nextPrime (a n) = a n + 4 ∨ nextPrime (a n) = a n + 6)

/-- The gap 4 case occurs infinitely often. -/
def H2 : Prop :=
  Set.Infinite {n : ℕ | 2 ≤ n ∧ nextPrime (a n) = a n + 4}

/-- The gap 6 case occurs infinitely often. -/
def H3 : Prop :=
  Set.Infinite {n : ℕ | 2 ≤ n ∧ nextPrime (a n) = a n + 6}

/-- A gap of 4 forces the next prime to start a twin pair. -/
def H4 : Prop :=
  (∀ n : ℕ, 2 ≤ n → nextPrime (a n) = a n + 4 → (nextPrime (a n) + 2).Prime)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a210465.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a210465_R1
