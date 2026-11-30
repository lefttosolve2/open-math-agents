import OMAStatements.S_oeis_a350034
import Mathlib

/-!
Reduction of oeis-a350034: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a350034_R1

open OMA.S_oeis_a350034

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ k : ℕ, a^[k] n = 1

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ k : ℕ, a^[k] n = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a350034.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a350034_R1
