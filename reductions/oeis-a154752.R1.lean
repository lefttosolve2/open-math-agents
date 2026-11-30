import OMAStatements.S_oeis_a154752
import Mathlib

/-!
Reduction of oeis-a154752: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a154752_R1

open OMA.S_oeis_a154752

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≠ 216 → Even n → (∃ t : ℕ, n = t * (t + 1) / 2) ∨
    ∃ p t : ℕ, p.Prime ∧ n = p + t * (t + 1) / 2

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ≠ 216 → Odd n → (∃ t : ℕ, n = t * (t + 1) / 2) ∨
    ∃ p t : ℕ, p.Prime ∧ n = p + t * (t + 1) / 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a154752.main := by
  intro he ho n h0 h1
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h1 h
  · exact ho n h0 h1 h

end OMA.R_oeis_a154752_R1
