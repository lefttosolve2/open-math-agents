import OMAStatements.S_oeis_a293273
import Mathlib

/-!
Reduction of oeis-a293273: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a293273_R1

open OMA.S_oeis_a293273

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ k : ℕ, 1 ≤ k ∧ k ≠ n ∧ recaman n ∣ recaman k

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ k : ℕ, 1 ≤ k ∧ k ≠ n ∧ recaman n ∣ recaman k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a293273.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a293273_R1
