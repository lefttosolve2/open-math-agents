import OMAStatements.S_oeis_a360521

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a360521.R1: the Fuzzball sequence split into codomain, distinctness and range

A360521 (Scott R. Shannon, Feb 2023) has `a(0) = 0` and, for `n > 0`, `a(n)` the smallest
positive number not used earlier such that neither the binary string of `a(n-1) + a(n)` nor its
reverse occurs as a block in the concatenation of the binary strings of `a(0), ..., a(n-1)`. The
entry conjectures that the sequence is a permutation of the positive integers, stated here as
`Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.

The three components of a bijection are different pieces of work:

* `H1` (codomain): every term from index 1 on is a positive integer, i.e. the `sInf` is attained.
  A binary string longer than the concatenation of the earlier ones cannot be a block of it, so
  admissible candidates always exist; the content of `H1` is that the greedy never gets stuck.
* `H2` (distinctness): no value repeats, since each new term is taken outside the earlier list.
* `H3` (range): every positive integer occurs. This is the open core. Admissibility of `m` is a
  condition on the one sum `a(n-1) + m` against a growing concatenation, and nothing known forces
  a prescribed integer into the admissible set.

`main` repacks `Set.BijOn`.
-/

namespace OMA.R_oeis_a360521_R1

open OMA.S_oeis_a360521

/-- Every term is positive: the admissible set is nonempty, so `sInf` never returns the junk value 0. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- No value is used twice: each term is chosen outside the earlier ones. -/
def H2 : Prop :=
  Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Every positive integer occurs. This is the open core. -/
def H3 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a360521.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a360521_R1
