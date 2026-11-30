import OMAStatements.S_oeis_a066818
import Mathlib

/-!
Reduction of oeis-a066818: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a066818_R1

open OMA.S_oeis_a066818

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → ∃ k : ℕ, 0 < k ∧ (n + ∑ i ∈ Finset.range k, sg i).Prime

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → ∃ k : ℕ, 0 < k ∧ (n + ∑ i ∈ Finset.range k, sg i).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a066818.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a066818_R1
