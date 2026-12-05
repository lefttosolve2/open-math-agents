import OMAStatements.S_oeis_a359858

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a359858.R1: the ones'-complement word-avoiding sequence split into its bijection parts

A359858 starts at 0 and takes the least unused positive `m` such that the ones' complement of the
binary string of `a(n-1) + m` is not a block of the concatenation of the earlier binary strings.
The conjecture is that the terms from index 1 on are a permutation of the positive integers.

* `H1` (codomain): every later term is positive.
* `H2` (distinctness): no value repeats.
* `H3` (range): every positive integer occurs.

This is the complement twin of A355611 in the same batch: there the forbidden block is the
difference itself, here the ones' complement of the sum.
-/

namespace OMA.R_oeis_a359858_R1

open OMA.S_oeis_a359858

/-- Every term lies in the target set. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- No value occurs twice. -/
def H2 : Prop :=
  Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Every element of the target set is attained. -/
def H3 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a359858.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a359858_R1
