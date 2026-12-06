import OMAStatements.S_oeis_a254661

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a254661.R1: positivity, the value-one list, and the two shifted forms of A254661

A254661 counts the triples `(x, y, z)` with `n = x(x+1)/2 + (2y)^2 + z(3z+1)/2`.  The entry
states one conjecture in three parts, and `main` is their conjunction:

* `H1`: the count is positive for every `n`.
* `H2`: the count is `1` exactly for the twelve listed `n`.
* `H3`: for `c = 2` and `c = 3`, every `n` is `x(x+1)/2 + c*y^2 + z(3z+1)/2`.

`H3` is the entry's separate claim about the two other even-square coefficients.
-/

namespace OMA.R_oeis_a254661_R1

open OMA.S_oeis_a254661

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, a n = 1 ↔ n ∈ ({0, 1, 2, 4, 9, 11, 13, 20, 35, 69, 75, 188} : Finset ℕ))

/-- Step H3. -/
def H3 : Prop :=
  ∀ c ∈ ({2, 3} : Finset ℕ), ∀ n : ℕ, ∃ x y z : ℕ,
          n = x * (x + 1) / 2 + c * y ^ 2 + z * (3 * z + 1) / 2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a254661.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a254661_R1
