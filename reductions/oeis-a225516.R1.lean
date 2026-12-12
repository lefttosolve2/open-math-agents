import OMAStatements.S_oeis_a225516

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a225516.R1: the A225430 prime permutation split into codomain, distinctness and range

A225516 lists the primes attached to A225430: for each integer `m` let `q m` be the odd part of
the decimal digit sum of `m^2`; `m` is new when `q m` is prime and has not occurred for a smaller
`m`, and `a(n)` is `q` at the `n`-th new `m`. The entry conjectures that these primes are a
permutation of all primes greater than 3, stated as `Set.BijOn a (Set.Ici 1) {p | p.Prime ∧ 5 ≤ p}`.

* `H1` (codomain): every term is a prime at least 5. Primality is part of the selection rule; the
  content is that `q` of a first occurrence is never 3 and no term falls outside the stated range,
  so the codomain really is the set of primes ≥ 5.
* `H2` (distinctness): the `n`-th new `m` is the first `m` with that value of `q`, so the values
  are pairwise different and the indexing is well defined.
* `H3` (range): every prime `p ≥ 5` occurs. This is the open core: whether a prime is hit depends
  on the digit sums of squares, and nothing known covers all primes.

`main` repacks `Set.BijOn`.
-/

namespace OMA.R_oeis_a225516_R1

open OMA.S_oeis_a225516

/-- Every term is a prime at least 5, so the codomain is as stated. -/
def H1 : Prop :=
  Set.MapsTo a (Set.Ici 1) {p : ℕ | p.Prime ∧ 5 ≤ p}

/-- No term repeats: each is the first occurrence of its value of `q`. -/
def H2 : Prop :=
  Set.InjOn a (Set.Ici 1)

/-- Every prime at least 5 occurs. This is the open core. -/
def H3 : Prop :=
  Set.SurjOn a (Set.Ici 1) {p : ℕ | p.Prime ∧ 5 ≤ p}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a225516.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a225516_R1
