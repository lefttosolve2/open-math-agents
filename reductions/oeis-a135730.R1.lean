import OMAStatements.S_oeis_a135730
import Mathlib

/-!
Reduction of oeis-a135730: split 3x-1 cycle reachability by parity of the start.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a135730_R1

open OMA.S_oeis_a135730

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → ∃ k : ℕ,
    threexMinusOne^[k] n = 1 ∨ threexMinusOne^[k] n = 5 ∨ threexMinusOne^[k] n = 17

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → ∃ k : ℕ,
    threexMinusOne^[k] n = 1 ∨ threexMinusOne^[k] n = 5 ∨ threexMinusOne^[k] n = 17

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a135730.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a135730_R1
