import OMAStatements.S_oeis_a401119
import Mathlib

/-!
Reduction of oeis-a401119: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a401119_R1

open OMA.S_oeis_a401119

def H1 : Prop := ∀ n : ℕ, 12 ≤ n → Even n → Even n → (n % 4 = 2 → a n = 2 * Nat.totient (n / 2) + 1) ∧
    (n % 8 = 4 → a n = 3) ∧
    (n % 8 = 0 → a n = 1)

def H2 : Prop := ∀ n : ℕ, 12 ≤ n → Odd n → Even n → (n % 4 = 2 → a n = 2 * Nat.totient (n / 2) + 1) ∧
    (n % 8 = 4 → a n = 3) ∧
    (n % 8 = 0 → a n = 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401119.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a401119_R1
