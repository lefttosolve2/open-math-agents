import OMAStatements.S_oeis_a252865
import Mathlib

/-!
Reduction of oeis-a252865: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a252865_R1

open OMA.S_oeis_a252865

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → (a n).Prime → (a (n + 1)).Prime → n ∈ ({2, 10, 38, 50, 56} : Finset ℕ)

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → (a n).Prime → (a (n + 1)).Prime → n ∈ ({2, 10, 38, 50, 56} : Finset ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a252865.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a252865_R1
