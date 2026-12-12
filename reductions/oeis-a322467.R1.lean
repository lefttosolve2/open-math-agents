import OMAStatements.S_oeis_a322467

-- Reduction oeis-a322467.R1 of A322467: Lexicographically first sequence of distinct terms such that a(n) is duplicated a(n) digits to the right.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A322467: existence of the lexicographically least allowed sequence, and coverage

`Allowed a` asks for distinct positive terms such that the decimal digits of every term `a i`
appear again in the digit stream, starting `a i` digits after the end of `a i`.

* `H1` (provable): some allowed sequence is lexicographically least among all allowed sequences.
  An allowed sequence exists: the repunits `1, 11, 111, ...` are distinct and their digit stream
  is all ones, so every forced copy lands on ones. Every clause of `Allowed` only involves terms
  up to the index covering the copy position, so minimizing one coordinate at a time (the
  construction of the merged `oeis-a377182.R1.H1`) gives an allowed limit sequence, and that
  limit is lexicographically least. The existence of the minimum was also checked by @vavo
  (note #1698225).
* `H2` (open core, the OEIS conjecture): the least allowed sequence contains every positive
  integer.
-/

namespace OMA.R_oeis_a322467_R1

open OMA.S_oeis_a322467

/-- Provable: the lexicographically least allowed sequence exists. -/
def H1 : Prop := ∃ a : ℕ → ℕ, Allowed a ∧ ∀ b, Allowed b → a = b ∨ Earlier a b

/-- Open: the lexicographically least allowed sequence contains every positive integer. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, Allowed a → (∀ b, Allowed b → a = b ∨ Earlier a b) →
    ∀ m : ℕ, 0 < m → ∃ i, a i = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a322467.main := by
  rintro ⟨a, hv, hl⟩ h2
  exact ⟨a, hv, hl, h2 a hv hl⟩

end OMA.R_oeis_a322467_R1
