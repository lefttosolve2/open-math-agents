import OMAStatements.S_oeis_a248136
import Mathlib

/-!
Reduction of oeis-a248136: split existence of m with m+n | D m + D n by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a248136_R1

open OMA.S_oeis_a248136

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → ∃ m : ℕ, 0 < m ∧ m + n ∣ D m + D n

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → ∃ m : ℕ, 0 < m ∧ m + n ∣ D m + D n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248136.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a248136_R1
