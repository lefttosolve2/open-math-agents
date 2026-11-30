import OMAStatements.S_oeis_a268913
import Mathlib

/-!
Reduction of oeis-a268913: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a268913_R1

open OMA.S_oeis_a268913

def H1 : Prop := ∀ n : ℕ, Even n → Odd n → 111 < n → ∃ M : Fin 3 → Fin 3 → ℕ, IsPrimeSemimagic M n

def H2 : Prop := ∀ n : ℕ, Odd n → Odd n → 111 < n → ∃ M : Fin 3 → Fin 3 → ℕ, IsPrimeSemimagic M n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a268913.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a268913_R1
