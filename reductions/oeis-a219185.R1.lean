import OMAStatements.S_oeis_a219185
import Mathlib

/-!
Reduction of oeis-a219185: split the odd-n and even-n Goldbach-like claims.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a219185_R1

open OMA.S_oeis_a219185

def H1 : Prop := ∀ n : ℕ, Odd n → 4676 < n → ∃ p q : ℕ, Counted n p q

def H2 : Prop := ∀ n : ℕ, Even n → 30986 < n → ∃ p q : ℕ, Counted n p q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a219185.main := by
  intro ho he n hn
  rcases hn with ⟨hnOdd, hnBound⟩ | ⟨hnEven, hnBound⟩
  · exact ho n hnOdd hnBound
  · exact he n hnEven hnBound

end OMA.R_oeis_a219185_R1
