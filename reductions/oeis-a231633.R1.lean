import OMAStatements.S_oeis_a231633

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a231633.R1: three conjunctions of A231633 as separate steps

A231633 counts the ways to write `n = x + y` with `x, y > 0` and `x^2 * y - 1` prime.  The entry
states:

* `H1`: the count is positive for every `n > 2`.
* `H2`: every `n > 4` has a representation with `x^2 * y + 1` prime.
* `H3`: every `n >= 2` has a representation with `(x*y)^2 + x*y + 1` prime.

These are the three conjuncts of `main`.
-/

namespace OMA.R_oeis_a231633_R1

open OMA.S_oeis_a231633

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 2 < n → 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, 4 < n → ∃ x, 0 < x ∧ x < n ∧ (x ^ 2 * (n - x) + 1).Prime)

/-- Step H3. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ x, 0 < x ∧ x < n ∧ ((x * (n - x)) ^ 2 + x * (n - x) + 1).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a231633.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a231633_R1
