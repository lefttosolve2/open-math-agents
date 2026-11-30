import OMAStatements.S_oeis_a195465
import Mathlib

/-!
Reduction of oeis-a195465: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a195465_R1

open OMA.S_oeis_a195465

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → Even n → ∃ p : ℕ, IsLeast {p | NGap n p} p ∧ (p + 2).Prime

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Odd n → ∃ p : ℕ, IsLeast {p | NGap n p} p ∧ (p + 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a195465.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a195465_R1
