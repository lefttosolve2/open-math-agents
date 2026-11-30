import OMAStatements.S_oeis_a260121
import Mathlib

/-!
Reduction of oeis-a260121: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a260121_R1

open OMA.S_oeis_a260121

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → ∃ k j : ℕ, 0 < k ∧ 0 < j ∧ pr (k * n) ^ 2 = pr (j * n) + 2

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → ∃ k j : ℕ, 0 < k ∧ 0 < j ∧ pr (k * n) ^ 2 = pr (j * n) + 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a260121.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a260121_R1
