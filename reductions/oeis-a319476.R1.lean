import OMAStatements.S_oeis_a319476
import Mathlib

/-!
Reduction of oeis-a319476: split the a(n²)=b(n-1)-1 identity by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a319476_R1

open OMA.S_oeis_a319476

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → a (n ^ 2) = b (n - 1) - 1

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → a (n ^ 2) = b (n - 1) - 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a319476.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a319476_R1
