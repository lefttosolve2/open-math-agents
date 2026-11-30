import OMAStatements.S_oeis_a220947
import Mathlib

/-!
Reduction of oeis-a220947: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a220947_R1

open OMA.S_oeis_a220947

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ p : ℕ, p.Prime ∧ p ≤ n ^ 2 + 12 ∧ Irreducible (f p n)

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ p : ℕ, p.Prime ∧ p ≤ n ^ 2 + 12 ∧ Irreducible (f p n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a220947.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a220947_R1
