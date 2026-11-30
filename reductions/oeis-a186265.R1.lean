import OMAStatements.S_oeis_a186265
import Mathlib

/-!
Reduction of oeis-a186265: split the twin-prime claim for a(n), n ≥ 7, by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a186265_R1

open OMA.S_oeis_a186265

def H1 : Prop := ∀ n : ℕ, 7 ≤ n → Even n → (a n).Prime ∧ (a n + 2).Prime

def H2 : Prop := ∀ n : ℕ, 7 ≤ n → Odd n → (a n).Prime ∧ (a n + 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a186265.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a186265_R1
