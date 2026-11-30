import OMAStatements.S_oeis_a245595
import Mathlib

/-!
Reduction of oeis-a245595: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a245595_R1

open OMA.S_oeis_a245595

def H1 : Prop := ∀ n : ℕ, 2 < n → Even n → ¬ Nat.nth Nat.Prime (n - 1) ∣ bell (2 * n)

def H2 : Prop := ∀ n : ℕ, 2 < n → Odd n → ¬ Nat.nth Nat.Prime (n - 1) ∣ bell (2 * n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a245595.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a245595_R1
