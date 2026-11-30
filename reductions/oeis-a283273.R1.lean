import OMAStatements.S_oeis_a283273
import Mathlib

/-!
Reduction of oeis-a283273: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a283273_R1

open OMA.S_oeis_a283273

def H1 : Prop := ∀ n : ℕ, Even n → (¬ ∃ k m : ℕ, n = 4 ^ k * (8 * m + 7)) → ∃ (x y : ℤ) (z : ℕ),
    (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧
    ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2

def H2 : Prop := ∀ n : ℕ, Odd n → (¬ ∃ k m : ℕ, n = 4 ^ k * (8 * m + 7)) → ∃ (x y : ℤ) (z : ℕ),
    (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧
    ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a283273.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a283273_R1
