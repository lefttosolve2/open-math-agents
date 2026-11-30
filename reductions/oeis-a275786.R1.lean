import OMAStatements.S_oeis_a275786
import Mathlib

/-!
Reduction of oeis-a275786: split injectivity of a by parity of the first argument.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a275786_R1

open OMA.S_oeis_a275786

def H1 : Prop := ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Even m → a m = a n → m = n

def H2 : Prop := ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Odd m → a m = a n → m = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275786.main := by
  intro he ho m n hm hn heq
  rcases Nat.even_or_odd m with h | h
  · exact he m n hm hn h heq
  · exact ho m n hm hn h heq

end OMA.R_oeis_a275786_R1
