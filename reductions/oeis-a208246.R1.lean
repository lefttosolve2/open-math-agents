import OMAStatements.S_oeis_a208246
import Mathlib

/-!
Reduction of oeis-a208246: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a208246_R1

open OMA.S_oeis_a208246

def H1 : Prop := ∀ n : ℕ, 8 < n → Even n → ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧
      IsPractical (q + 4) ∧ n = p + q

def H2 : Prop := ∀ n : ℕ, 8 < n → Odd n → ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧
      IsPractical (q + 4) ∧ n = p + q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a208246.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a208246_R1
