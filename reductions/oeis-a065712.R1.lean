import OMAStatements.S_oeis_a065712

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a065712.R1: the number of 1's in 2^n: finiteness, the counts N(x), and the last indices I(x)

A065712 is the number of digits equal to `1` in the decimal expansion of `2^n`.  The entry records
one conjecture (M. F. Hasler) with three parts, and `main` is their conjunction:

* `H1`: every value `x` occurs only finitely often.
* `H2`: for each of the listed counts `N(0), ..., N(10)`, the value `x` occurs exactly `N(x)` times.
* `H3`: for each of the listed indices `i(0), ..., i(11)`, `x` occurs at `i(x)` and at no later index.

`H1` is the finiteness of every level set; `H2` and `H3` are the explicit counts and last
occurrences, which already presuppose that level sets are finite.  `H3` is not a consequence of
`H2`: knowing how often a digit count occurs says nothing about where its last occurrence is.
-/

namespace OMA.R_oeis_a065712_R1

open OMA.S_oeis_a065712

/-- Step H1. -/
def H1 : Prop :=
  (∀ x : ℕ, {n : ℕ | a n = x}.Finite)

/-- Step H2. -/
def H2 : Prop :=
  (∀ x : ℕ, x < N.length → Nat.card {n : ℕ | a n = x} = N.getD x 0)

/-- Step H3. -/
def H3 : Prop :=
  (∀ x : ℕ, x < I.length → a (I.getD x 0) = x ∧ ∀ n : ℕ, a n = x → n ≤ I.getD x 0)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a065712.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a065712_R1
