import OMAStatements.S_oeis_a326923
import Mathlib

/-!
Reduction of oeis-a326923: split termination at 1 or 9 by parity of the start.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a326923_R1

open OMA.S_oeis_a326923

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → ∃ k : ℕ, f^[k] n = 1 ∨ f^[k] n = 9

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → ∃ k : ℕ, f^[k] n = 1 ∨ f^[k] n = 9

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a326923.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a326923_R1
