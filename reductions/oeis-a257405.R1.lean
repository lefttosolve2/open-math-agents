import OMAStatements.S_oeis_a257405

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a257405.R1: the primes-fixed permutation split into codomain, distinctness and range

A257405 (offset 1): `a(n) = n` when `n = 1` or `n` is prime; otherwise `a(n)` is the least number
not used earlier that shares a factor with `a(n-1)`. The data are
`1, 2, 3, 6, 5, 10, 7, 14, 4, 8, 11, 22, ...`, and the entry conjectures a permutation of the
positive integers.

* `H1` (codomain): every term is a positive integer — the `sInf` over unused numbers sharing a
  factor with the previous term is attained.
* `H2` (distinctness): no value repeats. The fixed points `a(n) = n` at prime indices are what
  makes this non-immediate: at a prime index `n` the value `n` must not have been used earlier by
  a composite index, so `H2` includes the claim that the free steps never pick a later prime.
* `H3` (range): every positive integer occurs. This is the open core: composite steps depend only
  on the previous term, and nothing known forces coverage.

`main` repacks `Set.BijOn`.
-/

namespace OMA.R_oeis_a257405_R1

open OMA.S_oeis_a257405

/-- Every term is positive: an unused multiple of the previous term always exists. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- No value repeats, including at the fixed prime indices. -/
def H2 : Prop :=
  Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Every positive integer occurs. This is the open core. -/
def H3 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a257405.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a257405_R1
