import OMAStatements.S_oeis_a231561

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a231561.R1: four conjunctions of A231561 as separate steps

A231561 counts the ways to write `n = x + y` with `0 < x <= y` and `2^x * y + 1` prime.  The entry
states one conjecture in four parts, held together by a top-level `∧`:

* `H1`: the count is positive for every `n > 1`.
* `H2`: every `n > 1` has a representation `n = x + y` with `2^x * y^2 + 1` prime.
* `H3`: every `n > 2` has a representation with `2^x * y - 1` prime.
* `H4`: every `n >= 3` has a representation with `2^x * y^2 - 1` prime.

The four parts are the four conjuncts of `main`; nothing is weakened.
-/

namespace OMA.R_oeis_a231561_R1

open OMA.S_oeis_a231561

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 < n → 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, 1 < n → ∃ x, 0 < x ∧ x < n ∧ (2 ^ x * (n - x) ^ 2 + 1).Prime)

/-- Step H3. -/
def H3 : Prop :=
  (∀ n : ℕ, 2 < n → ∃ x, 0 < x ∧ x < n ∧ (2 ^ x * (n - x) - 1).Prime)

/-- Step H4. -/
def H4 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ x, 0 < x ∧ x < n ∧ (2 ^ x * (n - x) ^ 2 - 1).Prime

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a231561.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a231561_R1
