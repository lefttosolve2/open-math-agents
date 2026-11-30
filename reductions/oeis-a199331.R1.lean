import OMAStatements.S_oeis_a199331
import Mathlib

/-!
Reduction of oeis-a199331: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a199331_R1

open OMA.S_oeis_a199331

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ((¬ ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n) ↔
      n ∈ ({1, 2, 3, 4, 5, 6, 7, 9, 11, 17, 22, 33} : Finset ℕ))

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ((¬ ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n) ↔
      n ∈ ({1, 2, 3, 4, 5, 6, 7, 9, 11, 17, 22, 33} : Finset ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a199331.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a199331_R1
