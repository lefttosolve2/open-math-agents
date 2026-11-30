import OMAStatements.S_oeis_a236412
import Mathlib

/-!
Reduction of oeis-a236412: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a236412_R1

open OMA.S_oeis_a236412

def H1 : Prop := ∀ n : ℕ, 17 < n → Even n → ∃ k m : ℕ, 0 < k ∧ k < n ∧
    8 * m = 4 * Nat.totient k + Nat.totient (n - k) ∧ (pt m ^ 2 + q m ^ 2).Prime

def H2 : Prop := ∀ n : ℕ, 17 < n → Odd n → ∃ k m : ℕ, 0 < k ∧ k < n ∧
    8 * m = 4 * Nat.totient k + Nat.totient (n - k) ∧ (pt m ^ 2 + q m ^ 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236412.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a236412_R1
