import OMAStatements.S_oeis_a347719
import Mathlib

/-!
Reduction of oeis-a347719: split the Ω(a(n)) ≤ 4 bound by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a347719_R1

open OMA.S_oeis_a347719

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ArithmeticFunction.cardFactors (a n) ≤ 4

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ArithmeticFunction.cardFactors (a n) ≤ 4

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a347719.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a347719_R1
