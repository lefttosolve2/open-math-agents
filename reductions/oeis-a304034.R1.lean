import OMAStatements.S_oeis_a304034
import Mathlib

/-!
Reduction of oeis-a304034: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a304034_R1

open OMA.S_oeis_a304034

def H1 : Prop := ∀ n : ℕ, 11 < n → Even n → ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + n % 2) * 3 ^ m) ∧
      n = p + 2 ^ k + (1 + n % 2) * 3 ^ m

def H2 : Prop := ∀ n : ℕ, 11 < n → Odd n → ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧
      Squarefree (2 ^ k + (1 + n % 2) * 3 ^ m) ∧
      n = p + 2 ^ k + (1 + n % 2) * 3 ^ m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a304034.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a304034_R1
