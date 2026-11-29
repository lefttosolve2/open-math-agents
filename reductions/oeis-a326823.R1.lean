import OMAStatements.S_oeis_a326823
import Mathlib

/-!
Reduction of oeis-a326823: split termination at 1 or 11 by parity of the start.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a326823_R1

open OMA.S_oeis_a326823

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ i : ℕ, f^[i] n = 1 ∨ f^[i] n = 11

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ i : ℕ, f^[i] n = 1 ∨ f^[i] n = 11

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a326823.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a326823_R1
