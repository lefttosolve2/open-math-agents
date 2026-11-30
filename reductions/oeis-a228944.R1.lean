import OMAStatements.S_oeis_a228944
import Mathlib

/-!
Reduction of oeis-a228944: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a228944_R1

open OMA.S_oeis_a228944

def H1 : Prop := ∀ n : ℕ, Even n → IsHighlyComposite n → ∃ a b : ℕ, IsHighlyAbundant a ∧ IsHighlyAbundant b ∧
      a ≤ 2 * n ∧ b ≤ 2 * n ∧ a = b + n

def H2 : Prop := ∀ n : ℕ, Odd n → IsHighlyComposite n → ∃ a b : ℕ, IsHighlyAbundant a ∧ IsHighlyAbundant b ∧
      a ≤ 2 * n ∧ b ≤ 2 * n ∧ a = b + n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a228944.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a228944_R1
