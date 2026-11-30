import OMAStatements.S_oeis_a005115
import Mathlib

/-!
Reduction of oeis-a005115: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a005115_R1

open OMA.S_oeis_a005115

def H1 : Prop := ∀ n : ℕ, 3 ≤ n → Even n → ∃ a d : ℕ, 0 < d ∧ a + (n - 1) * d ≤ n.factorial + 1 ∧
      ∀ i : Fin n, (a + (i : ℕ) * d).Prime

def H2 : Prop := ∀ n : ℕ, 3 ≤ n → Odd n → ∃ a d : ℕ, 0 < d ∧ a + (n - 1) * d ≤ n.factorial + 1 ∧
      ∀ i : Fin n, (a + (i : ℕ) * d).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005115.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a005115_R1
