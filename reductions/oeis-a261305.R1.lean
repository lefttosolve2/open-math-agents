import OMAStatements.S_oeis_a261305
import Mathlib

/-!
Reduction of oeis-a261305: split the a(n)=0 ⇒ prime implication by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a261305_R1

open OMA.S_oeis_a261305

def H1 : Prop := ∀ n : ℕ, 2 < n → Even n → a n = 0 → (5 * n + 4).Prime

def H2 : Prop := ∀ n : ℕ, 2 < n → Odd n → a n = 0 → (5 * n + 4).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261305.main := by
  intro he ho n hn hzero
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h hzero
  · exact ho n hn h hzero

end OMA.R_oeis_a261305_R1
