import OMAStatements.S_oeis_a306242

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a306242.R1: positivity, the value-one list, and the even-coordinate representation of A306242

A306242 counts the quadruples `(x, y, z, w)` of nonnegative integers with
`n = x(3x+1) + y(3y-1) + z(3z+2) + w(3w-2)`.  The entry states three claims, and `main` is their
conjunction:

* `H1`: the count is positive for every `n`.
* `H2`: the count is `1` only for `n = 0, 1, 2, 3, 4, 9, 13`.
* `H3`: every `n` is such a sum with `x` or `y` even.

`H3` is a separate representation claim with its own side condition; it does not follow from the
counting function's positivity or from the value-one list.
-/

namespace OMA.R_oeis_a306242_R1

open OMA.S_oeis_a306242

/-- Step H1. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < a n

/-- Step H2. -/
def H2 : Prop :=
  ∀ n : ℕ, (a n = 1 →
        n ∈ ({0, 1, 2, 3, 4, 9, 13} : Finset ℕ))

/-- Step H3. -/
def H3 : Prop :=
  (∀ n : ℕ, ∃ x y z w : ℕ, (Even x ∨ Even y) ∧
        x * (3 * x + 1) + y * (3 * y - 1) + z * (3 * z + 2) + w * (3 * w - 2) = n)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a306242.main := by
  intro h1 h2 h3 n
  exact ⟨⟨h1 n, h2 n⟩, h3 n⟩

end OMA.R_oeis_a306242_R1
