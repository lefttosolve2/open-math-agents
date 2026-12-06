import OMAStatements.S_oeis_a275603

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a275603.R1: the concatenation-prime permutation split into codomain, distinctness and range

A275603 is the lexicographically first sequence of distinct positive integers starting
`a 1 = 1` such that the decimal concatenation of `a n` and `|a n - a (n+1)|` is prime for every
`n` (Angelini and Falcoz); the entry conjectures that it is a permutation of the positive
integers. The statement builds it greedily: `concat x d = x * 10 ^ (Nat.digits 10 d).length + d`,
`P x m` says that concatenation is prime, and each new term is the least positive integer not
used that satisfies `P` with the previous term.

The three components of the permutation claim:

* `H1` (codomain): every term is positive. The terms are `sInf` of sets of positive numbers, so
  the content is that an admissible `m` always exists — that the greedy rule never gets stuck.
  A stuck prefix would put the junk value 0 into the sequence and make the claim false.
* `H2` (distinctness): no integer occurs twice, because each new term is taken outside the
  earlier ones.
* `H3` (range): every positive integer occurs. This is the open core: the admissible candidates
  are the `m` for which `concat (a n) |a n - m|` is prime, and nothing known shows that every
  integer is eventually of that shape for the running value `a n`.

`main` repacks `Set.BijOn`.
-/

namespace OMA.R_oeis_a275603_R1

open OMA.S_oeis_a275603

/-- Every term is positive: an admissible next term always exists. -/
def H1 : Prop :=
  Set.MapsTo a {n | 1 ≤ n} {m | 1 ≤ m}

/-- Distinct indices give distinct values: the rule never reuses a term. -/
def H2 : Prop :=
  Set.InjOn a {n | 1 ≤ n}

/-- Every positive integer occurs. The open core. -/
def H3 : Prop :=
  Set.SurjOn a {n | 1 ≤ n} {m | 1 ≤ m}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a275603.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a275603_R1
