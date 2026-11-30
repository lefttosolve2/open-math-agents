import OMAStatements.S_oeis_a228917
import Mathlib

/-!
Reduction of oeis-a228917: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a228917_R1

open OMA.S_oeis_a228917

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → ∃ s : Equiv.Perm (Fin (n + 1)), ∀ k : Fin (n + 1),
    (6 * ((s k).val + (s (k + 1)).val) - 1).Prime ∧ (6 * ((s k).val + (s (k + 1)).val) + 1).Prime

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → ∃ s : Equiv.Perm (Fin (n + 1)), ∀ k : Fin (n + 1),
    (6 * ((s k).val + (s (k + 1)).val) - 1).Prime ∧ (6 * ((s k).val + (s (k + 1)).val) + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a228917.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a228917_R1
