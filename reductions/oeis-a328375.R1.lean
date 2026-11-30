import OMAStatements.S_oeis_a328375
import Mathlib

/-!
Reduction of oeis-a328375: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a328375_R1

open OMA.S_oeis_a328375

def H1 : Prop := ∀ n : ℕ, 30536 < n → Even n → Nat.nth Has777 (n - 1) = n + 3623

def H2 : Prop := ∀ n : ℕ, 30536 < n → Odd n → Nat.nth Has777 (n - 1) = n + 3623

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a328375.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a328375_R1
