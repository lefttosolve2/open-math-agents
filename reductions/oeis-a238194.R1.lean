import OMAStatements.S_oeis_a238194
import Mathlib

/-!
Reduction of oeis-a238194: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a238194_R1

open OMA.S_oeis_a238194

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 7101 → Even n → (¬ Squarefree (v n) ↔ n ∈ listed)

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 7101 → Odd n → (¬ Squarefree (v n) ↔ n ∈ listed)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238194.main := by
  intro he ho n h0 h1
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h1 h
  · exact ho n h0 h1 h

end OMA.R_oeis_a238194_R1
