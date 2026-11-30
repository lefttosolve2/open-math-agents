import OMAStatements.S_oeis_a119018
import Mathlib

/-!
Reduction of oeis-a119018: split surjectivity onto m ≥ 2 by parity of m.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a119018_R1

open OMA.S_oeis_a119018

def H1 : Prop := ∀ m : ℕ, 2 ≤ m → Even m → ∃ n : ℕ, m ∈ terms n

def H2 : Prop := ∀ m : ℕ, 2 ≤ m → Odd m → ∃ n : ℕ, m ∈ terms n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a119018.main := by
  intro he ho m hm
  rcases Nat.even_or_odd m with h | h
  · exact he m hm h
  · exact ho m hm h

end OMA.R_oeis_a119018_R1
