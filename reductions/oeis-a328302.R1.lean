import OMAStatements.S_oeis_a328302
import Mathlib

/-!
Reduction of oeis-a328302: split the unit-step record claim by parity of k.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a328302_R1

open OMA.S_oeis_a328302

def H1 : Prop := ∀ k : ℕ, 2 ≤ k → Even k → b k ≤ 1 + (Finset.Icc 1 (k - 1)).sup b

def H2 : Prop := ∀ k : ℕ, 2 ≤ k → Odd k → b k ≤ 1 + (Finset.Icc 1 (k - 1)).sup b

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a328302.main := by
  intro he ho k hk
  rcases Nat.even_or_odd k with h | h
  · exact he k hk h
  · exact ho k hk h

end OMA.R_oeis_a328302_R1
