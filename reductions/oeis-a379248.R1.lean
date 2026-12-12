import OMAStatements.S_oeis_a379248

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a379248.R1: the shared-factor, no-equal-exponent permutation split into codomain, distinctness and range

A379248 (offset 1): `a(1) = 1`, `a(2) = 2`; for `n > 2`, `a(n)` is the smallest unused positive
number that shares a factor with `a(n-1)` while no prime has the same exponent in `a(n)` and in
`a(n-1)` (primes absent from `a(n)` have exponent 0, so only common primes matter). The entry
conjectures that the sequence is a permutation of the positive integers.

* `H1` (codomain): every term is positive — the set of admissible candidates is nonempty, because
  a large fresh prime times the square of the previous term shares a factor with it and changes the
  exponent of that prime. Were the set empty, `sInf` would put 0 into the sequence.
* `H2` (distinctness): each new term is chosen outside the earlier list.
* `H3` (range): every positive integer occurs. This is the open core: the exponent condition looks
  only at the immediately preceding term, so it excludes at most one exponent per prime and
  nothing known bounds how long a prescribed integer stays inadmissible.

`main` repacks `Set.BijOn`.
-/

namespace OMA.R_oeis_a379248_R1

open OMA.S_oeis_a379248

/-- Every term is positive: admissible candidates exist, so `sInf` is never 0. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- No value repeats: each term is taken outside the earlier ones. -/
def H2 : Prop :=
  Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Every positive integer occurs. This is the open core. -/
def H3 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a379248.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a379248_R1
