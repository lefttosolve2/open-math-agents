import OMAStatements.S_oeis_a242250
import Mathlib

/-!
Reduction of oeis-a242250: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a242250_R1

open OMA.S_oeis_a242250

def H1 : Prop := ∀ n : ℕ, 2 < n → Even n → ∃ g : ℕ, 0 < g ∧ g < pr n ∧ IsPR n g ∧ IsPR n (2 ^ g - 1) ∧
    IsPR n (Nat.factorial (g - 1))

def H2 : Prop := ∀ n : ℕ, 2 < n → Odd n → ∃ g : ℕ, 0 < g ∧ g < pr n ∧ IsPR n g ∧ IsPR n (2 ^ g - 1) ∧
    IsPR n (Nat.factorial (g - 1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242250.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a242250_R1
