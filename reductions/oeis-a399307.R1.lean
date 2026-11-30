import OMAStatements.S_oeis_a399307
import Mathlib

/-!
Reduction of oeis-a399307: split the Lucas–Collatz orbit claim by parity
of the start (away from multiples of five).
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a399307_R1

open OMA.S_oeis_a399307

def H1 : Prop := ∀ n : ℕ, 0 < n → ¬ 5 ∣ n → Even n →
    ∃ k : ℕ, (∃ j < 132, (step^[k]) n = a j) ∨ (step^[k]) n ∈ ({2, 4, 3, 1} : Finset ℕ)

def H2 : Prop := ∀ n : ℕ, 0 < n → ¬ 5 ∣ n → Odd n →
    ∃ k : ℕ, (∃ j < 132, (step^[k]) n = a j) ∨ (step^[k]) n ∈ ({2, 4, 3, 1} : Finset ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399307.main := by
  intro he ho n hn h5
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h5 h
  · exact ho n hn h5 h

end OMA.R_oeis_a399307_R1
