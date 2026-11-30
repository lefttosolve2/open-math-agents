import OMAStatements.S_oeis_a088910
import Mathlib

/-!
Reduction of oeis-a088910: split Rep existence with k≤5 by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a088910_R1

open OMA.S_oeis_a088910

def H1 : Prop := ∀ n : ℕ, Even n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5 ∧ Rep n k
def H2 : Prop := ∀ n : ℕ, Odd n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5 ∧ Rep n k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088910.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a088910_R1
