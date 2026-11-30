import OMAStatements.S_oeis_a398604
import Mathlib

/-!
Reduction of oeis-a398604: split a(n)=b(n) for n≥12 by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a398604_R1

open OMA.S_oeis_a398604

def H1 : Prop := ∀ n : ℕ, 12 ≤ n → Even n → a n = b n

def H2 : Prop := ∀ n : ℕ, 12 ≤ n → Odd n → a n = b n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a398604.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a398604_R1
