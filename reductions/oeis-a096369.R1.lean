import OMAStatements.S_oeis_a096369
import Mathlib

/-!
Reduction of oeis-a096369: split T(n,k) > 0 by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a096369_R1

open OMA.S_oeis_a096369

def H1 : Prop := ∀ n k : ℕ, 1 < n → Even n → k < n → 0 < T n k

def H2 : Prop := ∀ n k : ℕ, 1 < n → Odd n → k < n → 0 < T n k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a096369.main := by
  intro he ho n k hn hk
  rcases Nat.even_or_odd n with h | h
  · exact he n k hn h hk
  · exact ho n k hn h hk

end OMA.R_oeis_a096369_R1
