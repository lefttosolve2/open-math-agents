import OMAStatements.S_oeis_a352097

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a352097.R1: the Yellowstone-on-composites permutation split into codomain, distinctness and range

A352097 (offset 1): `a(1) = 4`, `a(2) = 9`; for `n > 2` with `i = a(n-2)`, `j = a(n-1)`, the term
`a(n)` is the least unused `k` that is coprime to `j` while `gcd(i, k)` is neither `i` nor `k` nor
1. The entry conjectures that the sequence is a permutation of the composite numbers.

* `H1` (codomain): every term is a composite number greater than 1. The conditions on
  `gcd(i, k)` make it a proper divisor of `k` larger than 1, so an admissible `k` cannot be 1 or
  prime; the content is that the admissible set is nonempty, so `sInf` is attained.
* `H2` (distinctness): each term is chosen outside the earlier ones.
* `H3` (range): every composite occurs. This is the open core: the rule ties a candidate to two
  neighbours only, and nothing known forces a prescribed composite into the admissible set.

`main` repacks `Set.BijOn`.
-/

namespace OMA.R_oeis_a352097_R1

open OMA.S_oeis_a352097

/-- Every term is a composite: admissible candidates exist and are proper multiples of a divisor of `a(n-2)`. -/
def H1 : Prop :=
  Set.MapsTo a (Set.Ici 1) {m : ℕ | 1 < m ∧ ¬ m.Prime}

/-- No value repeats: each term is new. -/
def H2 : Prop :=
  Set.InjOn a (Set.Ici 1)

/-- Every composite occurs. This is the open core. -/
def H3 : Prop :=
  Set.SurjOn a (Set.Ici 1) {m : ℕ | 1 < m ∧ ¬ m.Prime}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a352097.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a352097_R1
