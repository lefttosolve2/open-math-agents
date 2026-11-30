import OMAStatements.S_oeis_a256750
import Mathlib

/-!
Reduction of oeis-a256750: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a256750_R1

open OMA.S_oeis_a256750

def H1 : Prop := ∀ n : ℕ, Even n → ∃ k : ℕ, D^[k] n = 0 ∨ ∃ p : ℕ, p.Prime ∧ p ^ p ∣ D^[k] n

def H2 : Prop := ∀ n : ℕ, Odd n → ∃ k : ℕ, D^[k] n = 0 ∨ ∃ p : ℕ, p.Prime ∧ p ^ p ∣ D^[k] n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a256750.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a256750_R1
