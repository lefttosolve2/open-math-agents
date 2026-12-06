import OMAStatements.S_oeis_a065714

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a065714.R1: the number of 3's in 2^n: finiteness, the counts N(x), and the last indices I(x)

A065714 is the digit-`3` companion of A065712: the number of digits equal to `3` in the decimal
expansion of `2^n`.  The entry records one conjecture with three parts, and `main` is their
conjunction:

* `H1`: every value `x` occurs only finitely often.
* `H2`: for each of the listed counts `N(0), ..., N(11)`, the value `x` occurs exactly `N(x)` times.
* `H3`: for each of the listed indices `i(0), ..., i(14)`, `x` occurs at `i(x)` and at no later index.

As in A065712 the three parts are successive sharpenings of one another, each a separate open
statement about the same sequence.
-/

namespace OMA.R_oeis_a065714_R1

open OMA.S_oeis_a065714

/-- Step H1. -/
def H1 : Prop :=
  (∀ x : ℕ, {n : ℕ | a n = x}.Finite)

/-- Step H2. -/
def H2 : Prop :=
  (∀ x : ℕ, x < N.length → Nat.card {n : ℕ | a n = x} = N.getD x 0)

/-- Step H3. -/
def H3 : Prop :=
  (∀ x : ℕ, x < I.length → a (I.getD x 0) = x ∧ ∀ n : ℕ, a n = x → n ≤ I.getD x 0)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a065714.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a065714_R1
