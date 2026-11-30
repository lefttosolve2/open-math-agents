import OMAStatements.S_oeis_a306690
import Mathlib

/-!
Reduction of oeis-a306690: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a306690_R1

open OMA.S_oeis_a306690

def H1 : Prop := ∀ n : ℕ, Even n → ∃ (u v : ℕ) (x y z : ℤ), (n : ℤ) = (u : ℤ) ^ 4 + ((v : ℤ) * (v + 1) / 2) ^ 2 +
    (x * (3 * x + 1) / 2) ^ 2 + (y * (5 * y + 1) / 2) ^ 2 + (z * (9 * z + 1) / 2) ^ 2

def H2 : Prop := ∀ n : ℕ, Odd n → ∃ (u v : ℕ) (x y z : ℤ), (n : ℤ) = (u : ℤ) ^ 4 + ((v : ℤ) * (v + 1) / 2) ^ 2 +
    (x * (3 * x + 1) / 2) ^ 2 + (y * (5 * y + 1) / 2) ^ 2 + (z * (9 * z + 1) / 2) ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306690.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a306690_R1
