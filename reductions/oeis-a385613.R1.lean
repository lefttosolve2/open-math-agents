import OMAStatements.S_oeis_a385613
import Mathlib

/-!
Reduction of oeis-a385613: split eventual periodicity (when 0 is never hit)
by parity of the start.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a385613_R1

open OMA.S_oeis_a385613

def H1 : Prop := ∀ n : ℕ, Even n → (∀ k : ℕ, f^[k] n ≠ 0) →
    ∃ k p : ℕ, 0 < p ∧ f^[k + p] n = f^[k] n

def H2 : Prop := ∀ n : ℕ, Odd n → (∀ k : ℕ, f^[k] n ≠ 0) →
    ∃ k p : ℕ, 0 < p ∧ f^[k + p] n = f^[k] n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a385613.main := by
  intro he ho n hnever
  rcases Nat.even_or_odd n with h | h
  · exact he n h hnever
  · exact ho n h hnever

end OMA.R_oeis_a385613_R1
