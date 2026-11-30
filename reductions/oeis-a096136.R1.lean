import OMAStatements.S_oeis_a096136
import Mathlib

/-!
Reduction of oeis-a096136: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a096136_R1

open OMA.S_oeis_a096136

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ l : List ℕ, l.Perm (List.range' (tri (n - 1) + 1) n) ∧ n ∣ cat l

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ l : List ℕ, l.Perm (List.range' (tri (n - 1) + 1) n) ∧ n ∣ cat l

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a096136.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a096136_R1
