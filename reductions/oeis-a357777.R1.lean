import OMAStatements.S_oeis_a357777

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a357777.R1: the coprime-to-partial-sums permutation split into codomain, distinctness and range

A357777: `a(1) = 1`, `a(2) = 2`; each later term is the smallest unused positive `k` with
`gcd(k, a(n)) > 1` and `gcd(k, s(n)) = 1`, where `s(n) = a(1) + ... + a(n)`. The entry conjectures
a permutation of the positive integers.

* `H1` (codomain): every term is positive — an admissible `k` always exists, so the `sInf` is
  attained. This is a real condition: the two coprimality requirements pull in opposite directions.
* `H2` (distinctness): each term is new.
* `H3` (range): every positive integer occurs. This is the open core: the partial sum grows, and a
  candidate must avoid all of its prime factors while meeting those of the previous term.

`main` repacks `Set.BijOn`.
-/

namespace OMA.R_oeis_a357777_R1

open OMA.S_oeis_a357777

/-- Every term is positive: an admissible `k` exists at every step. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- No value repeats: each term is new. -/
def H2 : Prop :=
  Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Every positive integer occurs. This is the open core. -/
def H3 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a357777.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a357777_R1
