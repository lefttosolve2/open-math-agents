import OMAStatements.S_oeis_a282585
import Mathlib

/-!
Reduction of oeis-a282585: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a282585_R1

open OMA.S_oeis_a282585

def H1 : Prop := ∀ n : ℕ, 3 < n → Even n → ∃ a b c d : ℕ,
      IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
        IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧
        a + b + c + d = n

def H2 : Prop := ∀ n : ℕ, 3 < n → Odd n → ∃ a b c d : ℕ,
      IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
        IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧
        a + b + c + d = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282585.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a282585_R1
