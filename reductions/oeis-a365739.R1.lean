import OMAStatements.S_oeis_a365739
import Mathlib

/-!
Reduction of oeis-a365739: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a365739_R1

open OMA.S_oeis_a365739

def H1 : Prop := ∀ n : ℕ, 4 < n → Even n → longest (fun m => ¬ m.Prime) (10 ^ n) + 2 < longest (fun _ => True) (10 ^ n)

def H2 : Prop := ∀ n : ℕ, 4 < n → Odd n → longest (fun m => ¬ m.Prime) (10 ^ n) + 2 < longest (fun _ => True) (10 ^ n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a365739.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a365739_R1
