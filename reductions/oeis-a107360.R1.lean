import OMAStatements.S_oeis_a107360
import Mathlib

/-!
Reduction of oeis-a107360: split the three Mersenne/NA implications.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a107360_R1

open OMA.S_oeis_a107360

def H1 : Prop := ∀ p : ℕ, Odd p → (NA p ∧ (2 ^ p - 1).Prime) → ((2 ^ p + 1) / 3).Prime

def H2 : Prop := ∀ p : ℕ, Odd p → (NA p ∧ ((2 ^ p + 1) / 3).Prime) → (2 ^ p - 1).Prime

def H3 : Prop := ∀ p : ℕ, Odd p → ((2 ^ p - 1).Prime ∧ ((2 ^ p + 1) / 3).Prime) → NA p

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a107360.main := by
  intro h1 h2 h3 p hp
  exact ⟨h1 p hp, h2 p hp, h3 p hp⟩

end OMA.R_oeis_a107360_R1
