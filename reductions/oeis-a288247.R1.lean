import OMAStatements.S_oeis_a288247
import Mathlib

/-!
Reduction of oeis-a288247: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a288247_R1

open OMA.S_oeis_a288247

def H1 : Prop := ∀ n : ℕ, 15 < n → Even n → IsLeast {a : ℕ | ∃ x y : Equiv.Perm (Fin n),
      Valid (point x y) ∧ twiceArea (point x y) = a} (n - 2)

def H2 : Prop := ∀ n : ℕ, 15 < n → Odd n → IsLeast {a : ℕ | ∃ x y : Equiv.Perm (Fin n),
      Valid (point x y) ∧ twiceArea (point x y) = a} (n - 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a288247.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a288247_R1
