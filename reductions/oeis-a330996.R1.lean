import OMAStatements.S_oeis_a330996
import Mathlib

/-!
Reduction of oeis-a330996: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a330996_R1

open OMA.S_oeis_a330996

def H1 : Prop := ∀ n : ℕ, 5 < n → Even n → (p n : ℚ) / q n ≤ (p (n + 1) : ℚ) / q (n + 1)

def H2 : Prop := ∀ n : ℕ, 5 < n → Odd n → (p n : ℚ) / q n ≤ (p (n + 1) : ℚ) / q (n + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a330996.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a330996_R1
