import OMAStatements.S_oeis_a271510

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a271510.R1: positivity and the value-one list of A271510, split under the universal quantifier

A271510 counts the quadruples `(x, y, z, w)` of nonnegative integers with `y <= x`,
`x^2 + 8 y^2 + 16 z^2` a square and `n = x^2 + y^2 + z^2 + w^2`.  The entry states:

* `H1`: the count is positive for every `n`.
* `H2`: the count is `1` only for the eleven listed `n` and for `4^k q` with `q` in `{6, 15, 47, 138}`.

`H2` records the exceptional value-one family, including the `4^k` scaling, as stated.
-/

namespace OMA.R_oeis_a271510_R1

open OMA.S_oeis_a271510

/-- Step H1. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < a n

/-- Step H2. -/
def H2 : Prop :=
  ∀ n : ℕ, (a n = 1 →
     n ∈ ({0, 7, 23, 71, 77, 105, 191, 215, 311, 335, 2903} : Finset ℕ) ∨
     (∃ k m : ℕ, m ∈ ({6, 15, 47, 138} : Finset ℕ) ∧ n = 4 ^ k * m))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a271510.main := by
  intro h1 h2 n
  exact ⟨h1 n, h2 n⟩

end OMA.R_oeis_a271510_R1
