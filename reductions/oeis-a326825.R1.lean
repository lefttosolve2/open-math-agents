import OMAStatements.S_oeis_a326825
import Mathlib

/-!
Reduction of oeis-a326825: split termination at 1 or 5 by parity of the start.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a326825_R1

open OMA.S_oeis_a326825

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ i : ℕ, f^[i] n = 1 ∨ f^[i] n = 5

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ i : ℕ, f^[i] n = 1 ∨ f^[i] n = 5

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a326825.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a326825_R1
