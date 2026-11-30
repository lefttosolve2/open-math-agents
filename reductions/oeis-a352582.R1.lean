import OMAStatements.S_oeis_a352582
import Mathlib

/-!
Reduction of oeis-a352582: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a352582_R1

open OMA.S_oeis_a352582

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ q : ℕ, 1 ≤ q ∧ IsP (f n + q * f (n + 1))

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ q : ℕ, 1 ≤ q ∧ IsP (f n + q * f (n + 1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a352582.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a352582_R1
