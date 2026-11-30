import OMAStatements.S_oeis_a245688
import Mathlib

/-!
Reduction of oeis-a245688: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a245688_R1

open OMA.S_oeis_a245688

def H1 : Prop := ∀ n : ℕ, Even n → IsTerm n → n ≠ 99 → n ≠ 15075 → ∃ k : ℕ, n = lucas (2 * k)

def H2 : Prop := ∀ n : ℕ, Odd n → IsTerm n → n ≠ 99 → n ≠ 15075 → ∃ k : ℕ, n = lucas (2 * k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a245688.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a245688_R1
