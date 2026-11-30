import OMAStatements.S_oeis_a267124
import Mathlib

/-!
Reduction of oeis-a267124: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a267124_R1

open OMA.S_oeis_a267124

def H1 : Prop := ∀ n : ℕ, Even n → Odd n → 3 ≤ n → ∃ p m : ℕ, p.Prime ∧ IsPrimitivePractical m ∧ p + m = n

def H2 : Prop := ∀ n : ℕ, Odd n → Odd n → 3 ≤ n → ∃ p m : ℕ, p.Prime ∧ IsPrimitivePractical m ∧ p + m = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a267124.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a267124_R1
