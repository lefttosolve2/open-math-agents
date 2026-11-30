import OMAStatements.S_oeis_a214784
import Mathlib

/-!
Reduction of oeis-a214784: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a214784_R1

open OMA.S_oeis_a214784

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → IsA214783 n (n - 4) → n.Prime

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → IsA214783 n (n - 4) → n.Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214784.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a214784_R1
