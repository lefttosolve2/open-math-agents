import OMAStatements.S_oeis_a391791
import Mathlib

/-!
Reduction of oeis-a391791: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a391791_R1

open OMA.S_oeis_a391791

def H1 : Prop := ∀ n : ℕ, 9 < n → Even n → ∀ c ∈ Finset.Icc 1 n,
    U (n - 1) ((Finset.Icc 1 n).erase c) c 0 ≤
      U (n - 1) ((Finset.Icc 1 n).erase ((n + 3) / 2)) ((n + 3) / 2) 0

def H2 : Prop := ∀ n : ℕ, 9 < n → Odd n → ∀ c ∈ Finset.Icc 1 n,
    U (n - 1) ((Finset.Icc 1 n).erase c) c 0 ≤
      U (n - 1) ((Finset.Icc 1 n).erase ((n + 3) / 2)) ((n + 3) / 2) 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a391791.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a391791_R1
