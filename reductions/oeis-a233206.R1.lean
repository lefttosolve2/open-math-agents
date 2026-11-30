import OMAStatements.S_oeis_a233206
import Mathlib

/-!
Reduction of oeis-a233206: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a233206_R1

open OMA.S_oeis_a233206

def H1 : Prop := ∀ n : ℕ, 3 < n → Even n → ∃ k m : ℕ, 0 < k ∧ k ≤ m ∧ n = k + m ∧ (Nat.factorial k + prime m).Prime

def H2 : Prop := ∀ n : ℕ, 3 < n → Odd n → ∃ k m : ℕ, 0 < k ∧ k ≤ m ∧ n = k + m ∧ (Nat.factorial k + prime m).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a233206.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a233206_R1
