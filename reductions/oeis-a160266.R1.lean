import OMAStatements.S_oeis_a160266
import Mathlib

/-!
Reduction of oeis-a160266: split the coset-descent Collatz claim by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a160266_R1

open OMA.S_oeis_a160266

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n →
    ∃ k : ℕ, cosets ((f^[k] (2 * n + 1) - 1) / 2) < cosets n

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n →
    ∃ k : ℕ, cosets ((f^[k] (2 * n + 1) - 1) / 2) < cosets n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a160266.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a160266_R1
