import OMAStatements.S_oeis_a111677
import Mathlib

/-!
Reduction of oeis-a111677: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a111677_R1

open OMA.S_oeis_a111677

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → Even n → (a n = 0 ↔ n % 5 = 3)

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Odd n → (a n = 0 ↔ n % 5 = 3)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a111677.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a111677_R1
