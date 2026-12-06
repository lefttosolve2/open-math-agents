import OMAStatements.S_oeis_a270533

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a270533.R1: positivity and the value-one list of A270533, split under the universal quantifier

A270533 counts the triples `(x, y, z)` with `x, y >= 0`, `z` an integer and
`n = x^4 + x^3 + y^2 + z(3z-1)/2`.  The entry states one conjecture in two parts, and `main` is
`∀ n, P n ∧ Q n`:

* `H1`: the count is positive for every `n`.
* `H2`: the count is `1` only for the sixteen listed `n`.

The target keeps the two parts inside one `∀ n`; here each part gets its own `∀ n`, which is
equivalent and is reassembled pointwise.
-/

namespace OMA.R_oeis_a270533_R1

open OMA.S_oeis_a270533

/-- Step H1. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < a n

/-- Step H2. -/
def H2 : Prop :=
  ∀ n : ℕ, (a n = 1 →
    n ∈ ({0, 20, 22, 70, 87, 167, 252, 388, 562, 636, 658, 873, 2598, 14979, 18892,
      20824} : Finset ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a270533.main := by
  intro h1 h2 n
  exact ⟨h1 n, h2 n⟩

end OMA.R_oeis_a270533_R1
