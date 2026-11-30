import OMAStatements.S_oeis_a341670
import Mathlib

/-!
Reduction of oeis-a341670: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a341670_R1

open OMA.S_oeis_a341670

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∀ p : ℕ, IsGreatest (S1 n) p ↔ IsGreatest (S2 n) p

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∀ p : ℕ, IsGreatest (S1 n) p ↔ IsGreatest (S2 n) p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a341670.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a341670_R1
