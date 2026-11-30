import OMAStatements.S_oeis_a214786
import Mathlib

/-!
Reduction of oeis-a214786: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a214786_R1

open OMA.S_oeis_a214786

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ((A214783 n : ℤ) = (n : ℤ) - 4 ∨ (A214783 n : ℤ) = (n : ℤ) + 6) → n.Prime

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ((A214783 n : ℤ) = (n : ℤ) - 4 ∨ (A214783 n : ℤ) = (n : ℤ) + 6) → n.Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214786.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a214786_R1
