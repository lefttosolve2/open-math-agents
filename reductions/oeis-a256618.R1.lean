import OMAStatements.S_oeis_a256618

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a256618.R1: Zumkeller's A121217 permutation split into codomain, distinctness and range

A121217 (offset 1): `a(1) = 1`, `a(2) = 2`, `a(3) = 3`; for `n > 3`, `a(n)` is the smallest
positive integer not used earlier that is not coprime to `a(n-2)`. Reinhard Zumkeller conjectured
(Apr 2015) that A121217 is a permutation of the positive integers; A256618 is then its inverse.
The statement keeps the underlying claim as
`Set.BijOn A121217 {n | 1 ≤ n} {m | 1 ≤ m}`.

* `H1` (codomain): every term is a positive integer — the admissible set is nonempty, since from
  index 2 on the terms are at least 2 and own unused multiples. Otherwise `sInf` would give 0.
* `H2` (distinctness): each new term is chosen outside the earlier list.
* `H3` (range): every positive integer occurs. This is the open core: the rule compares a
  candidate only with the term two places back, so it can postpone an integer indefinitely.

`main` repacks `Set.BijOn`.
-/

namespace OMA.R_oeis_a256618_R1

open OMA.S_oeis_a256618

/-- Every term is positive: unused multiples of `a(n-2)` always exist. -/
def H1 : Prop :=
  Set.MapsTo A121217 {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- No value repeats: each term is outside the earlier list. -/
def H2 : Prop :=
  Set.InjOn A121217 {n : ℕ | 1 ≤ n}

/-- Every positive integer occurs. This is the open core. -/
def H3 : Prop :=
  Set.SurjOn A121217 {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a256618.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a256618_R1
