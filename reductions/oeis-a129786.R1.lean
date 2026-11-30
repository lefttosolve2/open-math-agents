import OMAStatements.S_oeis_a129786
import Mathlib

/-!
Reduction of oeis-a129786: split the a(n) ≥ 3 claim by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a129786_R1

open OMA.S_oeis_a129786

def H1 : Prop := ∀ n k : ℕ, 5 ≤ n → Even n → IsLeastValid n k → 3 ≤ k

def H2 : Prop := ∀ n k : ℕ, 5 ≤ n → Odd n → IsLeastValid n k → 3 ≤ k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a129786.main := by
  intro he ho n k hn hleast
  rcases Nat.even_or_odd n with h | h
  · exact he n k hn h hleast
  · exact ho n k hn h hleast

end OMA.R_oeis_a129786_R1
