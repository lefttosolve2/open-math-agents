import OMAStatements.S_oeis_a334810
import Mathlib

/-!
Reduction of oeis-a334810: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a334810_R1

open OMA.S_oeis_a334810

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → (a n = 0 ↔ Nat.nth Nat.Prime (n - 1) ∈ ({2, 3, 5, 7, 13, 19, 109} : Set ℕ))

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → (a n = 0 ↔ Nat.nth Nat.Prime (n - 1) ∈ ({2, 3, 5, 7, 13, 19, 109} : Set ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a334810.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a334810_R1
