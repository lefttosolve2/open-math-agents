import OMAStatements.S_oeis_a133501
import Mathlib

/-!
Reduction of oeis-a133501: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a133501_R1

open OMA.S_oeis_a133501

def H1 : Prop := ∀ n : ℕ, Even n → ∃ k : ℕ, powertrain (powertrain^[k] n) = powertrain^[k] n

def H2 : Prop := ∀ n : ℕ, Odd n → ∃ k : ℕ, powertrain (powertrain^[k] n) = powertrain^[k] n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a133501.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a133501_R1
