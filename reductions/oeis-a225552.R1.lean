import OMAStatements.S_oeis_a225552
import Mathlib

/-!
Reduction of oeis-a225552: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a225552_R1

open OMA.S_oeis_a225552

def H1 : Prop := ∀ n : ℕ, 24 < n → Even n → (a n : ℤ) = 2 * n - 3 + (((n + 1) / 2 : ℕ) : ℤ) - ((n / 6 : ℕ) : ℤ)

def H2 : Prop := ∀ n : ℕ, 24 < n → Odd n → (a n : ℤ) = 2 * n - 3 + (((n + 1) / 2 : ℕ) : ℤ) - ((n / 6 : ℕ) : ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a225552.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a225552_R1
