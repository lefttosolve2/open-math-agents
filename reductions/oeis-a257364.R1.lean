import OMAStatements.S_oeis_a257364
import Mathlib

/-!
Reduction of oeis-a257364: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a257364_R1

open OMA.S_oeis_a257364

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
    Nat.primeCounting (p * n) ^ 2 = Nat.primeCounting (q * n) ^ 2 + Nat.primeCounting (r * n) ^ 2

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
    Nat.primeCounting (p * n) ^ 2 = Nat.primeCounting (q * n) ^ 2 + Nat.primeCounting (r * n) ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257364.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a257364_R1
