import OMAStatements.S_oeis_a394416

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a394416.R1: the downward gcd walk with fresh radicals split into its bijection parts

A394416 starts `1, 2`; the next term is the greatest unused number below the previous term that
shares a factor with it while `rad(m * previous)` is a new adjacent-product radical, and if there
is none, the smallest unused number above it with the same properties. Shannon conjectures a
permutation of the positive integers.

* `H1` (codomain): every term is positive.
* `H2` (distinctness): no term repeats.
* `H3` (range): every positive integer occurs.

The `sSup`/`sInf` choice and the radical bookkeeping belong to the step; the three components of
the bijection are stated separately.
-/

namespace OMA.R_oeis_a394416_R1

open OMA.S_oeis_a394416

/-- Every term lies in the target set. -/
def H1 : Prop :=
  Set.MapsTo a {n | 1 ≤ n} {m | 1 ≤ m}

/-- No value occurs twice. -/
def H2 : Prop :=
  Set.InjOn a {n | 1 ≤ n}

/-- Every element of the target set is attained. -/
def H3 : Prop :=
  Set.SurjOn a {n | 1 ≤ n} {m | 1 ≤ m}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a394416.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a394416_R1
