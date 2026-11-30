import OMAStatements.S_oeis_a132129
import Mathlib

/-!
Reduction of oeis-a132129: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a132129_R1

open OMA.S_oeis_a132129

def H1 : Prop := ∀ n : ℕ, 3 < n → Even n → ∃ p, IsGreatest (DistinctDigitPrimes n) p ∧ (Nat.digits n p).length = n - 1

def H2 : Prop := ∀ n : ℕ, 3 < n → Odd n → ∃ p, IsGreatest (DistinctDigitPrimes n) p ∧ (Nat.digits n p).length = n - 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a132129.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a132129_R1
