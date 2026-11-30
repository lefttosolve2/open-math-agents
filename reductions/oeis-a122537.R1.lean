import OMAStatements.S_oeis_a122537
import Mathlib

/-!
Reduction of oeis-a122537: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a122537_R1

open OMA.S_oeis_a122537

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → (n ^ 2 ∣ a n ↔ n ∈ ({1, 2, 4, 5, 10} : Finset ℕ))

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → (n ^ 2 ∣ a n ↔ n ∈ ({1, 2, 4, 5, 10} : Finset ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a122537.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a122537_R1
