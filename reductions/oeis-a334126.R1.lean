import OMAStatements.S_oeis_a334126
import Mathlib

/-!
Reduction of oeis-a334126: split surjectivity of the sequence by parity of m.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a334126_R1

open OMA.S_oeis_a334126

def H1 : Prop := ∀ m : ℕ, 1 ≤ m → Even m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

def H2 : Prop := ∀ m : ℕ, 1 ≤ m → Odd m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a334126.main := by
  intro he ho m hm
  rcases Nat.even_or_odd m with h | h
  · exact he m hm h
  · exact ho m hm h

end OMA.R_oeis_a334126_R1
