import OMAStatements.S_oeis_a271026

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a271026.R1: positivity and the value-one list of A271026, split under the universal quantifier

A271026 counts the quadruples `(x, y, z, w)` with `x, y, z` nonnegative, `w` an integer and
`n = x^7 + y^4 + z^3 + w(3w+1)/2`.  The entry states one conjecture in two parts:

* `H1`: the count is positive for every `n`.
* `H2`: the count is `1` only for the fifteen listed `n`.

`H2` is a statement about the counting function, not about any one representation, so it does not
follow from `H1`.
-/

namespace OMA.R_oeis_a271026_R1

open OMA.S_oeis_a271026

/-- Step H1. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < a n

/-- Step H2. -/
def H2 : Prop :=
  ∀ n : ℕ, (a n = 1 →
     n ∈ ({0, 47, 61, 62, 112, 175, 448, 573, 714, 1073, 1175, 1839, 2167, 8043, 13844} : Finset
     ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a271026.main := by
  intro h1 h2 n
  exact ⟨h1 n, h2 n⟩

end OMA.R_oeis_a271026_R1
