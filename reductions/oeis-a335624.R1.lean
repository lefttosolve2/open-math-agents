import OMAStatements.S_oeis_a335624

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a335624.R1: the 8-divisibility positivity and the zero set of A335624

A335624 counts the quadruples `(x, y, z, w)` of nonnegative integers with `x + 3 y + 4 z` a square
and `n = x^2 + y^2 + z^2 + w^2`.  The entry states two claims:

* `H1`: the count is positive whenever `8` does not divide `n`.
* `H2`: the count is `0` exactly for `n = 2^(4k+3) m` with `m` in `{1, 3, 5, 43}`.

The two are complementary: `H1` is about nonvanishing off the multiples of `8` that are not in the
zero family, `H2` characterizes the zeros as an equivalence.
-/

namespace OMA.R_oeis_a335624_R1

open OMA.S_oeis_a335624

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, ¬ 8 ∣ n → 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, a n = 0 ↔
        ∃ k m : ℕ, m ∈ ({1, 3, 5, 43} : Finset ℕ) ∧ n = 2 ^ (4 * k + 3) * m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a335624.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a335624_R1
