import OMAStatements.S_oeis_a237523

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a237523.R1: positivity, the value-one list and the square-totient variant of A237523

A237523 counts the `0 < k < n/2` for which `phi(k*(n-k)) + 1` is a square.  The entry states:

* `H1`: the count is positive for every `n > 7`.
* `H2`: the count is `1` exactly for `n = 8, 9, 13, 15, 20, 132`.
* `H3`: for `n > 5` outside `10, 15, 20, 60, 105`, some `0 < k < n/2` makes `phi(k*(n-k))` a square.

These are the three conjuncts of `main`.
-/

namespace OMA.R_oeis_a237523_R1

open OMA.S_oeis_a237523

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 7 < n → 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, a n = 1 ↔ n = 8 ∨ n = 9 ∨ n = 13 ∨ n = 15 ∨ n = 20 ∨ n = 132)

/-- Step H3. -/
def H3 : Prop :=
  ∀ n : ℕ, 5 < n → n ≠ 10 → n ≠ 15 → n ≠ 20 → n ≠ 60 → n ≠ 105 →
          ∃ k, 0 < k ∧ 2 * k < n ∧ IsSquare (Nat.totient (k * (n - k)))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a237523.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a237523_R1
