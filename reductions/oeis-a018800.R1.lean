import OMAStatements.S_oeis_a018800
import Mathlib

/-!
Reduction of oeis-a018800: split the digit-length bound for a(n) by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a018800_R1

open OMA.S_oeis_a018800

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → Even n → ∀ d k : ℕ, BeginsWith n (a n) d k → k < n

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Odd n → ∀ d k : ℕ, BeginsWith n (a n) d k → k < n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a018800.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a018800_R1
