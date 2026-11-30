import OMAStatements.S_oeis_a348058
import Mathlib

/-!
Reduction of oeis-a348058: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a348058_R1

open OMA.S_oeis_a348058

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ k : ℕ, n < k ∧ A235137 k ≡ n [MOD k]

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ k : ℕ, n < k ∧ A235137 k ≡ n [MOD k]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a348058.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a348058_R1
