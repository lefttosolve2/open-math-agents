import OMAStatements.S_oeis_a389368
import Mathlib

/-!
Reduction of oeis-a389368: split by parity of the start.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a389368_R1

open OMA.S_oeis_a389368

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ m : ℕ, a^[m] n = 1
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ m : ℕ, a^[m] n = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a389368.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a389368_R1
