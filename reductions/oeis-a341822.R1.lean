import OMAStatements.S_oeis_a341822
import Mathlib

/-!
Reduction of oeis-a341822: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a341822_R1

open OMA.S_oeis_a341822

def H1 : Prop := ∀ n : ℕ, Even n → (a n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2)

def H2 : Prop := ∀ n : ℕ, Odd n → (a n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a341822.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a341822_R1
