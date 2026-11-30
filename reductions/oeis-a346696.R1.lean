import OMAStatements.S_oeis_a346696
import Mathlib

/-!
Reduction of oeis-a346696: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a346696_R1

open OMA.S_oeis_a346696

def H1 : Prop := ∀ n : ℕ, Even n → ∃ k : ℕ, 0 < k ∧ p n ∣ p (n + k)

def H2 : Prop := ∀ n : ℕ, Odd n → ∃ k : ℕ, 0 < k ∧ p n ∣ p (n + k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a346696.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a346696_R1
