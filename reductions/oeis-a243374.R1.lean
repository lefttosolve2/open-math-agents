import OMAStatements.S_oeis_a243374
import Mathlib

/-!
Reduction of oeis-a243374: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a243374_R1

open OMA.S_oeis_a243374

def H1 : Prop := ∀ n : ℕ, 0 < n → (n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) → Even n → ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime

def H2 : Prop := ∀ n : ℕ, 0 < n → (n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) → Odd n → ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a243374.main := by
  intro he ho n h0 h1
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h1 h
  · exact ho n h0 h1 h

end OMA.R_oeis_a243374_R1
