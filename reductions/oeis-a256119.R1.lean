import OMAStatements.S_oeis_a256119
import Mathlib

/-!
Reduction of oeis-a256119: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a256119_R1

open OMA.S_oeis_a256119

def H1 : Prop := ∀ n : ℕ, Even n → ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1)

def H2 : Prop := ∀ n : ℕ, Odd n → ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a256119.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a256119_R1
