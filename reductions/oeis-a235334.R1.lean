import OMAStatements.S_oeis_a235334
import Mathlib

/-!
Reduction of oeis-a235334: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a235334_R1

open OMA.S_oeis_a235334

def H1 : Prop := ∀ n : ℕ, 3 < n → Even n → (∀ a b : ℕ, 0 < a → 0 < b → a * b = n → IsSquare (a + b)) → (∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ n = p * (p + 2)) ∧ IsSquare (n + 1)

def H2 : Prop := ∀ n : ℕ, 3 < n → Odd n → (∀ a b : ℕ, 0 < a → 0 < b → a * b = n → IsSquare (a + b)) → (∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ n = p * (p + 2)) ∧ IsSquare (n + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235334.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a235334_R1
