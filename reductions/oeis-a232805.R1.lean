import OMAStatements.S_oeis_a232805

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a232805.R1: the self-describing nonprime-chunk permutation split into codomain, distinctness and range

A232805 is Eric Angelini's self-describing sequence: `a(n)` is the length of the `n`-th chunk of
nonprimes in the sequence itself, the chunks being separated by single primes, and it is the
lexicographically least such sequence starting with a prime. `Valid f` collects the three
conditions on a candidate sequence (distinct positive terms, a prime first term, and the primes
exactly at the positions `pos f k`), and `a` is built term by term as the least `m` that keeps the
prefix extendable to a valid sequence. The entry conjectures a permutation of the positive
integers.

* `H1` (codomain): every term is a positive integer, i.e. the `sInf` over extendable extensions is
  attained — a finite prefix can always be continued. A stuck prefix would insert the junk value 0.
* `H2` (distinctness): each term of a valid sequence is new, and every prefix built here extends to
  a valid sequence.
* `H3` (range): every positive integer occurs. This is the open core: lexicographic minimality
  constrains the early terms and says nothing about whether a large integer is ever the least
  admissible continuation.

`main` repacks `Set.BijOn`.
-/

namespace OMA.R_oeis_a232805_R1

open OMA.S_oeis_a232805

/-- Every term is positive: every finite prefix extends, so `sInf` is attained. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- No value repeats: prefixes extend to valid sequences, whose terms are distinct. -/
def H2 : Prop :=
  Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Every positive integer occurs. This is the open core. -/
def H3 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a232805.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a232805_R1
