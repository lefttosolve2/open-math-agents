import OMAStatements.S_oeis_a232502

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a232502.R1: positivity, the value-one list and the plus variant of A232502

A232502 counts the ways to write `n = k + m` with `0 < k < m` and `2*prime(m) - prime(k)` prime.
The entry states one conjecture in three parts:

* `H1`: the count is positive for every `n > 4`.
* `H2`: the count equals `1` exactly for `n` in the ten listed values.
* `H3`: every `n > 4` has a representation with `2*prime(m) + prime(k)` prime.

These are the three conjuncts of `main`.
-/

namespace OMA.R_oeis_a232502_R1

open OMA.S_oeis_a232502

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 4 < n → 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ({5, 6, 7, 9, 11, 14, 17, 21, 34, 43} : Finset ℕ)))

/-- Step H3. -/
def H3 : Prop :=
  ∀ n : ℕ, 4 < n → ∃ k, 0 < k ∧ 2 * k < n ∧ (2 * prime (n - k) + prime k).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a232502.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a232502_R1
