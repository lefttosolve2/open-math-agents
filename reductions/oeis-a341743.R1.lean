import OMAStatements.S_oeis_a341743
import Mathlib

/-!
Reduction of oeis-a341743: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a341743_R1

open OMA.S_oeis_a341743

def H1 : Prop := ∀ n : ℕ, 4 ≤ n → Even n → (T n (n + 1) : ℚ) = (n.factorial : ℚ) * ((n : ℚ) - 4) / 8

def H2 : Prop := ∀ n : ℕ, 4 ≤ n → Odd n → (T n (n + 1) : ℚ) = (n.factorial : ℚ) * ((n : ℚ) - 4) / 8

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a341743.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a341743_R1
