import OMAStatements.S_oeis_a329574
import Mathlib

/-!
Reduction of oeis-a329574: split surjectivity into even and odd range values.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a329574_R1

open OMA.S_oeis_a329574

def H1 : Prop := ∀ a : ℕ → ℕ, IsEarliest a → ∀ n : ℕ, Even n → ∃ k, a k = n

def H2 : Prop := ∀ a : ℕ → ℕ, IsEarliest a → ∀ n : ℕ, Odd n → ∃ k, a k = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329574.main := by
  intro he ho a ha n
  rcases Nat.even_or_odd n with h | h
  · exact he a ha n h
  · exact ho a ha n h

end OMA.R_oeis_a329574_R1
