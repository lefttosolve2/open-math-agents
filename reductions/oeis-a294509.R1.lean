import OMAStatements.S_oeis_a294509
import Mathlib

/-!
Reduction of oeis-a294509: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a294509_R1

open OMA.S_oeis_a294509

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≠ 5 → Even n → ∀ m : ℕ, n < m → a n ≤ (f n m : WithTop ℤ)

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ≠ 5 → Odd n → ∀ m : ℕ, n < m → a n ≤ (f n m : WithTop ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a294509.main := by
  intro he ho n h0 h1
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h1 h
  · exact ho n h0 h1 h

end OMA.R_oeis_a294509_R1
