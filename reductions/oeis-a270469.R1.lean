import OMAStatements.S_oeis_a270469

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a270469.R1: positivity and the value-one list of A270469, split under the universal quantifier

A270469 counts the triples `(x, y, z)` with `x, y >= 0`, `z` a nonzero integer and
`n = x^3 + y(y+1) + z(3z+2)`.  The entry states one conjecture in two parts, and `main` is
`∀ n, P n ∧ Q n`:

* `H1`: the count is positive for every `n > 0`.
* `H2`: the count is `1` only for the twelve listed `n`.

The target keeps the two parts inside one `∀ n`; here each part gets its own `∀ n`, which is
equivalent (`∀ n, P n ∧ Q n` iff `(∀ n, P n) ∧ (∀ n, Q n)`) and is reassembled pointwise.
-/

namespace OMA.R_oeis_a270469_R1

open OMA.S_oeis_a270469

/-- Step H1. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → 0 < a n

/-- Step H2. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (a n = 1 →
    n ∈ ({1, 2, 3, 4, 5, 6, 10, 12, 20, 27, 56, 101} : Finset ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a270469.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_oeis_a270469_R1
