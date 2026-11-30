import OMAStatements.S_oeis_a131939
import Mathlib

/-!
Reduction of oeis-a131939: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a131939_R1

open OMA.S_oeis_a131939

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ m : ℕ, IsThreeAlmostPrime m ∧ IsThreeAlmostPrime (m + n) ∧
    ∀ j : ℕ, m < j → j < m + n → ¬ IsThreeAlmostPrime j

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ m : ℕ, IsThreeAlmostPrime m ∧ IsThreeAlmostPrime (m + n) ∧
    ∀ j : ℕ, m < j → j < m + n → ¬ IsThreeAlmostPrime j

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a131939.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a131939_R1
