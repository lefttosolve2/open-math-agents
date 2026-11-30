import OMAStatements.S_oeis_a357579
import Mathlib

/-!
Reduction of oeis-a357579: split surjectivity onto non-powers by parity of m.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a357579_R1

open OMA.S_oeis_a357579

def H1 : Prop := ∀ m : ℕ, Even m → ¬ IsPow m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

def H2 : Prop := ∀ m : ℕ, Odd m → ¬ IsPow m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357579.main := by
  intro he ho m hm
  rcases Nat.even_or_odd m with h | h
  · exact he m h hm
  · exact ho m h hm

end OMA.R_oeis_a357579_R1
