import OMAStatements.S_oeis_a219157
import Mathlib

/-!
Reduction of oeis-a219157: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a219157_R1

open OMA.S_oeis_a219157

def H1 : Prop := ∀ n : ℕ, 30000 < n → Even n → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q

def H2 : Prop := ∀ n : ℕ, 30000 < n → Odd n → n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a219157.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a219157_R1
