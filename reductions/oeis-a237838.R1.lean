import OMAStatements.S_oeis_a237838
import Mathlib

/-!
Reduction of oeis-a237838: split a(n) > 0 for n > 1 by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a237838_R1

open OMA.S_oeis_a237838

def H1 : Prop := ∀ n : ℕ, 1 < n → Even n → 0 < a n

def H2 : Prop := ∀ n : ℕ, 1 < n → Odd n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237838.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a237838_R1
