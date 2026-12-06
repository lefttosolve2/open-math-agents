import OMAStatements.S_oeis_a166040

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a166040.R1: zeros of Jacobi partial sums: odd values occur, infinitely often, and even values occur

A166040 counts the `u` in `1, ..., 2n` where the partial sum `sum_{i=1..u} J(i, 2n+1)` of Jacobi
symbols is zero.  Antti Karttunen stated four conjectures; the entry itself disputes the fourth, so
the statement keeps the first three and `main` is their conjunction:

* `H1`: every odd natural number occurs as a value.
* `H2`: every odd natural number occurs infinitely often.
* `H3`: every even natural number occurs as a value.

`H2` implies `H1`, so the split isolates how much stronger the infinitude statement is than mere
occurrence, while `H3` is about the disjoint class of even values.
-/

namespace OMA.R_oeis_a166040_R1

open OMA.S_oeis_a166040

/-- Step H1. -/
def H1 : Prop :=
  (∀ m : ℕ, Odd m → ∃ n, a n = m)

/-- Step H2. -/
def H2 : Prop :=
  (∀ m : ℕ, Odd m → {n : ℕ | a n = m}.Infinite)

/-- Step H3. -/
def H3 : Prop :=
  (∀ m : ℕ, Even m → ∃ n, a n = m)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a166040.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a166040_R1
