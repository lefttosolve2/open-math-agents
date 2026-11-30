import OMAStatements.S_oeis_a260232
import Mathlib

/-!
Reduction of oeis-a260232: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a260232_R1

open OMA.S_oeis_a260232

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∀ r : ℚ, 0 < r → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ r = (Nat.primeCounting (p * n) : ℚ) / Nat.primeCounting (q * n)

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∀ r : ℚ, 0 < r → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ r = (Nat.primeCounting (p * n) : ℚ) / Nat.primeCounting (q * n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a260232.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a260232_R1
