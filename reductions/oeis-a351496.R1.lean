import OMAStatements.S_oeis_a351496

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a351496.R1: the largest/second-largest gcd permutation split into codomain, distinctness and range

A351496 is the lexicographically earliest infinite sequence of distinct positive numbers such
that, for `n > 2`, `a n` has a common factor with the largest of the earlier terms and is
coprime to the second largest (Scott R. Shannon). The statement encodes the lexicographic
condition through `Extendable`: `terms (k+1)` appends the least `m` for which the prefix is
still the start of a valid infinite sequence, and `Valid` bundles positivity, distinctness and
the two gcd conditions `1 < gcd (f n) (largest f n)` and `gcd (f n) (second f n) = 1`.

The three components:

* `H1` (codomain): every term is positive — the `sInf` is attained, so every prefix extends by
  some positive value. Without this the junk value 0 could enter and break the claim.
* `H2` (distinctness): no value repeats; distinctness is a clause of `Valid`.
* `H3` (range): every positive integer occurs. This is the open core: the constraints refer to
  the two largest earlier values, which change as the sequence grows, and no known argument
  shows that every integer stays usable.

`main` repacks `Set.BijOn`.
-/

namespace OMA.R_oeis_a351496_R1

open OMA.S_oeis_a351496

/-- Every term is positive: every prefix has a valid continuation. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- No value repeats. -/
def H2 : Prop :=
  Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Every positive integer occurs. The open core. -/
def H3 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a351496.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a351496_R1
