import OMAStatements.S_oeis_a104246
import Mathlib

/-!
Reduction of oeis-a104246: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a104246_R1

open OMA.S_oeis_a104246

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = n

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a104246.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a104246_R1
