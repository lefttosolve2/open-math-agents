import OMAStatements.S_oeis_a401036
import Mathlib

/-!
Reduction of oeis-a401036: split closed form for n≥5 by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a401036_R1

open OMA.S_oeis_a401036

def H1 : Prop := ∀ n : ℕ, 5 ≤ n → Even n → a n = 2 * Nat.totient (2 * n + 1) + 2
def H2 : Prop := ∀ n : ℕ, 5 ≤ n → Odd n → a n = 2 * Nat.totient (2 * n + 1) + 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401036.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a401036_R1
