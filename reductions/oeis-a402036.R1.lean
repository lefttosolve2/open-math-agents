import OMAStatements.S_oeis_a402036
import Mathlib

/-!
Reduction of oeis-a402036: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a402036_R1

open OMA.S_oeis_a402036

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ i p : ℕ, 0 < p ∧ chowla^[i + p] n = chowla^[i] n

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ i p : ℕ, 0 < p ∧ chowla^[i + p] n = chowla^[i] n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a402036.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a402036_R1
