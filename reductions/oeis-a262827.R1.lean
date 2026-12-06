import OMAStatements.S_oeis_a262827

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a262827.R1: positivity and the value-one list of A262827, split under the universal quantifier

A262827 counts the ordered quadruples `(w, x, y, z)` of nonnegative integers with
`n = w^2 + x^3 + y^4 + 2 z^4`.  The entry states one conjecture in two parts, and `main` is
`∀ n, P n ∧ Q n`:

* `H1`: the count is positive for every `n`.
* `H2`: the count is `1` only for the 41 listed `n`.

The target keeps the two parts inside one `∀ n`; here each part gets its own `∀ n`, which is
equivalent and is reassembled pointwise.
-/

namespace OMA.R_oeis_a262827_R1

open OMA.S_oeis_a262827

/-- Step H1. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < a n

/-- Step H2. -/
def H2 : Prop :=
  ∀ n : ℕ, (a n = 1 →
     n ∈ ({0, 14, 15, 21, 22, 23, 62, 71, 78, 87, 136, 216, 405, 437, 448, 477, 535, 583, 591,
     623, 671, 696, 885, 950, 1046, 1135, 1206, 1208, 1248, 1317, 2288, 2383, 2543, 3167,
     3717, 3974, 6847, 7918, 8328, 9096, 21935} : Finset ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262827.main := by
  intro h1 h2 n
  exact ⟨h1 n, h2 n⟩

end OMA.R_oeis_a262827_R1
